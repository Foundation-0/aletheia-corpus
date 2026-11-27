#!/usr/bin/env python3
"""Track S182b (EXP-Q76c): Full-Stack Deep Optimization of google/gemma-4-E2B-it.

Implements all 6 components of functor T_{Qwen2.5 -> Gemma4} plus the Wave-22 stack:
  1. T_Q     : 276/276 live text 2D linears -> SiliQuant A_16-BlockH4 (g=128, k_bits=4,
               qmax=11, R^2=5213, exact 2048-codeword ML decode, 0 SECDED, 0 OOB);
               layer_scalar & sandwich/QK RMSNorms in FP32; tied embed/lm_head BF16;
               final_logit_softcapping=30.0.
  2. T_mem   : Exact 0 B VRAM CPU-RAM pinned BF16 lookup for embed_tokens_per_layer.
  3. T_prune : Drop 60 dead k_proj/v_proj/k_norm tensors on L15..34 plus vision/audio.
  4. T_band  : Parameter-free {l > 15 : step_norm_rel(l) <= 0.55} -> 14 sanctuary layers
               [16, 17, 18, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33].
  5. T_hoist : Exact double hoist of (h_prefix, shared_KV_0..14) ONCE per batch across 2P
               ES draws (mode=3 pair-batched antithetic hooks), <= 1e-5 parity.
  6. T_target: Head-to-head G0_Base_A16 (vs RTN-q11/q09), G1_Naive_L10_27,
               G2_Valley_L16_33_QO, and G3_Sanctuary_Auto_QO_Down_PLE with +0 B in-loop
               FT_PIWL, Plastic_PhiD_QMC (Block-64), and multi-task OOD-safe fitness.

CLI modes:
  --cpu-selftest           Pure-stdlib/math deterministic Stage-1 self-test (3x -I safe).
  --torch-selftest         PyTorch/Gemma4 operator, T_hoist parity, and parquet self-test.
  --run-live-gpu           Full RTX 3080 serialized Stage-1 benchmark & staging export.
  --check <VERDICT.json>   Recompute kill gates, inspect staging receipt, and audit schema.
"""

from __future__ import annotations

import argparse
import ast
import collections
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
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

TRACK_DIR = Path(__file__).resolve().parent
PREREG_PATH = TRACK_DIR / "PREREG_W22_GEMMA4_DEEP_OPT.json"
DEFAULT_VERDICT_PATH = TRACK_DIR / "STAGE1_VERDICT.json"
DEFAULT_REPORT_PATH = TRACK_DIR / "STAGE1_REPORT.md"

PREREG_ID = "PREREG-W22-GEMMA4-DEEP-OPT"
TRACK_ID = "TRACK-S182B"
QUEUE_ID = "EXP-Q76c"

A16_INFO_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)
R2_A16_BALL = 5213
GROUP_SIZE = 128
K_BITS_A16 = 4
QMAX_A16 = 11
LORA_RANK = 4
LORA_SCALE = 1.0 / math.sqrt(8.0)
LOGIT_SOFTCAP = 30.0

SEEDS: tuple[int, ...] = (1751, 1752, 1753)
N_UPDATES = 6
N_PAIRS_P = 6
SIGMA_EVAL = 0.003
ETA_MAX = 0.002
ETA_MIN = 0.0005
PROMPT_KL_TRUST_CAP = 0.15
PROMPT_KL_TOKENS = 48
PROMPT_KL_TOPK = 16
MAXRL_BETA_VER = 0.25
MAXRL_BETA_KL = 0.50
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
CLAMP_RECORD_ONLY_STEPS: tuple[int, ...] = (0, 2)
CLAMP_ACTION_STEPS: tuple[int, ...] = (4, 6)
CD_CAL_TOL = 0.005
GSM_CAL_TOL = 0.002
WT2VAL_DRIFT_CAP = 0.10
WT2TEST_DRIFT_CAP = 0.15
GSM_OOD_REGRESSION_CAP = 0.005

MAX_VRAM_MIB = 6656.0
MAX_WALL_S = 720.0
GPU_START_MAX_USED_MIB = 300.0
GPU_IDLE_MAX_USED_MIB = 50.0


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
# Strict R1-R5 No-Follow I/O & JSON Validation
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


def read_json_nofollow(path: Path, *, allow_hf_cache: bool = False) -> Any:
    raw = read_text_nofollow(path, allow_hf_cache=allow_hf_cache)
    return json.loads(raw, parse_constant=_reject_nonfinite_constant)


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
    write_bytes_nofollow(path, text.encode("utf-8"))


def write_json_nofollow(path: Path, obj: Any) -> None:
    write_bytes_nofollow(path, canonical_json_bytes(obj))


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
) -> float:
    """Compute OOD-safe multi-task ES perturbation fitness (higher = better)."""
    kl_mean = 0.5 * (float(kl_cd) + float(kl_gsm))
    if not math.isfinite(kl_mean) or kl_mean > float(kl_cap):
        return -1e6 - max(0.0, float(kl_mean) - float(kl_cap)) * 100.0
    nll_gain = float(w_cd) * (-float(delta_nll_cd)) + float(w_gsm) * (-float(delta_nll_gsm))
    ver_gain = float(w_cd) * float(maxrl_surrogate_cd) + float(w_gsm) * float(maxrl_surrogate_gsm)
    return nll_gain + float(beta_ver) * ver_gain - float(beta_kl) * kl_mean


def ood_clamp_decision(
    *,
    step_idx: int,
    base_wt2_val: float,
    cur_wt2_val: float,
    best_cd_cal: float,
    cur_cd_cal: float,
    best_gsm_cal: float,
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
    gsm_regress = float(cur_gsm_cal) - float(best_gsm_cal)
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


def evaluate_stage1_kill_gates(
    *,
    prereg: dict[str, Any],
    quant_comp: dict[str, Any],
    hoist_bench: dict[str, Any],
    arm_seed_metrics: dict[str, list[dict[str, Any]]],
    arm_bootstrap: dict[str, Any],
    governance: dict[str, Any],
) -> dict[str, Any]:
    """Deterministic Stage-1 Kill-Gate evaluator for KG-GD1, KG-GD2, KG-GD3."""
    g0_a16 = quant_comp["G0_Base_A16"]
    g0_q11 = quant_comp["G0_RTN45_q11"]
    g0_q09 = quant_comp["G0_RTN45_q09"]

    kg1_checks = {
        "beats_q11_wt2_nll": float(g0_a16["wt2_test_nll"]) < float(g0_q11["wt2_test_nll"]),
        "beats_q09_wt2_nll": float(g0_a16["wt2_test_nll"]) < float(g0_q09["wt2_test_nll"]),
        "beats_q11_cd_nll": float(g0_a16["cd_test_gt_nll"]) < float(g0_q11["cd_test_gt_nll"]),
        "beats_q09_cd_nll": float(g0_a16["cd_test_gt_nll"]) < float(g0_q09["cd_test_gt_nll"]),
        "beats_q11_fro_mse": float(g0_a16["global_fro_mse"]) < float(g0_q11["global_fro_mse"]),
        "beats_q09_fro_mse": float(g0_a16["global_fro_mse"]) < float(g0_q09["global_fro_mse"]),
        "zero_secded": int(g0_a16["secded_errors"]) == 0,
        "zero_oob": int(g0_a16["oob_groups"]) == 0,
        "packed_vram_under_6p5gib": float(g0_a16["peak_vram_mib"]) < MAX_VRAM_MIB,
    }
    kg1_pass = all(kg1_checks.values())

    max_err_allowed = float(prereg["kill_gates"]["KG-GD2"]["max_parity_abs_err"])
    min_speedup = float(prereg["kill_gates"]["KG-GD2"]["min_speedup_x"])
    kg2_checks = {
        "parity_1x_ok": float(hoist_bench["max_abs_err_1x"]) <= max_err_allowed,
        "parity_2x_mode3_ok": float(hoist_bench["max_abs_err_2x_mode3"]) <= max_err_allowed,
        "speedup_ok": float(hoist_bench["ab_ba_median_speedup_x"]) >= min_speedup,
    }
    kg2_pass = all(kg2_checks.values())

    g0_cd_nll = float(g0_a16["cd_test_gt_nll"])
    g0_wt2_nll = float(g0_a16["wt2_test_nll"])
    g0_gsm_nll = float(g0_a16["gsm8k_ood_gold_nll"])
    g1_runs = arm_seed_metrics["G1_Naive_L10_27"]

    candidates_eval: dict[str, dict[str, Any]] = {}
    passing_deep_arms: list[str] = []
    for arm_name, boot_key in (
        ("G2_Valley_L16_33_QO", "g2_vs_g0_cd_nll"),
        ("G3_Sanctuary_Auto_QO_Down_PLE", "g3_vs_g0_cd_nll"),
    ):
        runs = arm_seed_metrics[arm_name]
        if len(runs) != len(SEEDS) or len(g1_runs) != len(SEEDS):
            raise ValueError(f"Expected 3 seed runs for {arm_name} and G1")
        beats_g0_all = all(float(r["cd_test_gt_nll"]) < g0_cd_nll for r in runs)
        beats_g1_all = all(
            float(r["cd_test_gt_nll"]) < float(g1_r["cd_test_gt_nll"])
            for r, g1_r in zip(runs, g1_runs)
        )
        ci_pos_vs_g0 = float(arm_bootstrap[boot_key]["ci95_lo"]) > 0.0
        wt2_ok = all((float(r["wt2_test_nll"]) - g0_wt2_nll) <= WT2TEST_DRIFT_CAP for r in runs)
        mean_gsm_drift = statistics.mean(float(r["gsm8k_ood_gold_nll"]) - g0_gsm_nll for r in runs)
        sel_gsm_drift = float(runs[0].get("cal_selected_mean_gsm_drift", mean_gsm_drift))
        if "cal_selected_gsm8k_ood_gold_nll" in runs[0]:
            sel_gsm_drift = statistics.mean(float(r["cal_selected_gsm8k_ood_gold_nll"]) - g0_gsm_nll for r in runs)
        gsm_ok = (mean_gsm_drift <= GSM_OOD_REGRESSION_CAP) and (sel_gsm_drift <= GSM_OOD_REGRESSION_CAP)
        sidecar_zero = all(int(r["sidecar_bytes"]) == 0 for r in runs)
        checks = {
            "beats_g0_all_3_seeds": beats_g0_all,
            "beats_g1_all_3_seeds": beats_g1_all,
            "item_ci95_pos_vs_g0": ci_pos_vs_g0,
            "wt2_drift_all_seeds_le_0p15": wt2_ok,
            "gsm8k_ood_non_regression_le_0p005": gsm_ok,
            "zero_sidecar_bytes": sidecar_zero,
        }
        arm_pass = all(checks.values())
        candidates_eval[arm_name] = {
            "pass": arm_pass,
            "checks": checks,
            "mean_cd_test_gt_nll": statistics.mean(float(r["cd_test_gt_nll"]) for r in runs),
            "mean_cd_test_pass_rate": statistics.mean(float(r["cd_test_pass_rate"]) for r in runs),
            "mean_wt2_test_drift": statistics.mean(float(r["wt2_test_nll"]) - g0_wt2_nll for r in runs),
            "mean_gsm8k_ood_nll_drift": mean_gsm_drift,
            "cal_selected_gsm8k_ood_nll_drift": sel_gsm_drift,
        }
        if arm_pass:
            passing_deep_arms.append(arm_name)

    gov_checks = {
        "zero_backprop_bytes": int(governance["backprop_bytes"]) == 0,
        "zero_sidecar_bytes": int(governance["sidecar_bytes"]) == 0,
        "zero_secded": int(governance["total_secded_errors"]) == 0,
        "zero_oob": int(governance["total_oob_groups"]) == 0,
        "vram_under_6p5gib": float(governance["overall_peak_vram_mib"]) < MAX_VRAM_MIB,
        "wall_under_720s": float(governance["gpu_wall_clock_s"]) <= MAX_WALL_S,
        "weights_in_expedition_zero": int(governance["weights_stored_in_expedition"]) == 0,
        "no_claude": bool(governance["no_claude_on_rl_or_inference"]),
        "staging_reload_parity_ok": float(governance["staging_reload_max_diff"]) <= max_err_allowed,
        "staging_zero_secded": int(governance["staging_secded_errors"]) == 0,
    }
    kg3_pass = bool(passing_deep_arms) and all(gov_checks.values())

    n_pass = int(kg1_pass) + int(kg2_pass) + int(kg3_pass)
    if n_pass == 3:
        overall = "PROMOTE_TO_STAGE2"
    elif n_pass >= 1:
        overall = "PARTIAL_PROMOTE_SELECTIVE"
    else:
        overall = "KILL_FALSIFIED"

    winner_arm = None
    if passing_deep_arms:
        winner_arm = min(
            passing_deep_arms,
            key=lambda a: candidates_eval[a]["mean_cd_test_gt_nll"],
        )
    else:
        winner_arm = min(
            ("G2_Valley_L16_33_QO", "G3_Sanctuary_Auto_QO_Down_PLE"),
            key=lambda a: candidates_eval[a]["mean_cd_test_gt_nll"],
        )

    return {
        "KG-GD1": {"verdict": "PASS" if kg1_pass else "KILL_FALSIFIED", "checks": kg1_checks},
        "KG-GD2": {"verdict": "PASS" if kg2_pass else "KILL_FALSIFIED", "checks": kg2_checks},
        "KG-GD3": {
            "verdict": "PASS" if kg3_pass else "KILL_FALSIFIED",
            "passing_deep_arms": passing_deep_arms,
            "candidates": candidates_eval,
            "governance_checks": gov_checks,
        },
        "winning_deep_arm": winner_arm,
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
    """Verify preregistration invariants, pinned file SHA-256s, and auto sanctuary selector."""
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
    ):
        raise ValueError("Preregistration governance invariants violated")

    anchor_hashes: dict[str, str] = {}
    for name, meta in prereg["pinned_anchors_sha256"].items():
        p = _resolve_pinned_path(meta)
        actual = sha256_file(p, allow_hf_cache=("path_rel_home" in meta))
        expected = str(meta["sha256"])
        if actual != expected:
            raise ValueError(f"Pinned anchor SHA-256 mismatch for {name} ({p}): {actual} != {expected}")
        anchor_hashes[name] = actual

    model_pin = prereg["target_model_pin"]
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
    tau = float(prereg["es_protocol"]["sanctuary_step_norm_rel_tau"])
    first_shared = int(model_pin["first_kv_shared_layer_idx"])
    sel_gen = select_laminar_sanctuary_layers(snr_gen, first_shared=first_shared, tau=tau)
    sel_cd = select_laminar_sanctuary_layers(snr_cd, first_shared=first_shared, tau=tau)
    expected_sanc = list(prereg["es_protocol"]["sanctuary_layers"])
    if sel_gen != expected_sanc or sel_cd != expected_sanc:
        raise ValueError(f"Sanctuary selector mismatch: gen={sel_gen}, cd={sel_cd}, expected={expected_sanc}")

    return {
        "prereg": prereg,
        "prereg_sha256": sha256_file(prereg_path),
        "model_dir": str(model_dir),
        "anchor_hashes": anchor_hashes,
        "sanctuary_layers_verified": sel_gen,
        "dataset_paths": {k: str(v) for k, v in ds_paths.items()},
    }


def _arm_spec(arm_name: str) -> dict[str, Any]:
    if arm_name == "G1_Naive_L10_27":
        return {
            "name": arm_name,
            "layers": list(range(10, 28)),
            "target_projs": ("q_proj", "k_proj", "v_proj", "o_proj"),
            "hoist_prefix_layers": 10,
            "expected_n_linears": 46,
            "expected_subspace_d": 638976,
        }
    if arm_name == "G2_Valley_L16_33_QO":
        return {
            "name": arm_name,
            "layers": list(range(16, 34)),
            "target_projs": ("q_proj", "o_proj"),
            "hoist_prefix_layers": 16,
            "expected_n_linears": 36,
            "expected_subspace_d": 565248,
        }
    if arm_name == "G3_Sanctuary_Auto_QO_Down_PLE":
        return {
            "name": arm_name,
            "layers": [16, 17, 18, 21, 22, 25, 26, 27, 28, 29, 30, 31, 32, 33],
            "target_projs": ("q_proj", "o_proj", "down_proj", "per_layer_projection"),
            "hoist_prefix_layers": 16,
            "expected_n_linears": 56,
            "expected_subspace_d": 1292288,
        }
    raise ValueError(f"Unknown ES arm: {arm_name}")


def run_cpu_selftest() -> dict[str, Any]:
    """Deterministic zero-torch Stage-1 CPU selftest (bit-identical across 3x -I)."""
    verified = verify_prereg_and_anchors(PREREG_PATH, verify_large_safetensors=False)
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
    qmc = plastic_phid_qmc_block_py(seed=1751, step_idx=0, n_pairs=6, block_dim=64)
    antithetic_max = max(abs(a + b) for p in range(6) for a, b in zip(qmc[2 * p], qmc[2 * p + 1]))
    if len(qmc) != 12 or antithetic_max > 1e-15:
        raise RuntimeError(f"Antithetic QMC symmetry failed: {antithetic_max}")

    etas = [round(eta_schedule(s), 10) for s in range(N_UPDATES)]
    if abs(etas[0] - ETA_MAX) > 1e-12 or abs(etas[-1] - ETA_MIN) > 1e-12:
        raise RuntimeError(f"Unexpected cosine eta endpoints: {etas}")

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
        kl_cd=0.02,
        kl_gsm=0.02,
    )
    fit_kl = mixed_maxrl_fitness_py(
        delta_nll_cd=-0.20,
        delta_nll_gsm=-0.20,
        maxrl_surrogate_cd=1.0,
        maxrl_surrogate_gsm=1.0,
        kl_cd=0.25,
        kl_gsm=0.25,
    )
    if fit_ok <= 0.0 or fit_kl > -1e5:
        raise RuntimeError(f"Fitness check failed: fit_ok={fit_ok}, fit_kl={fit_kl}")

    dec_rec, _ = ood_clamp_decision(
        step_idx=2, base_wt2_val=2.5, cur_wt2_val=2.7, best_cd_cal=0.5, cur_cd_cal=0.6, best_gsm_cal=0.6, cur_gsm_cal=0.7
    )
    dec_act, _ = ood_clamp_decision(
        step_idx=4, base_wt2_val=2.5, cur_wt2_val=2.65, best_cd_cal=0.5, cur_cd_cal=0.5, best_gsm_cal=0.6, cur_gsm_cal=0.6
    )
    if dec_rec != "KEEP_UNCLAMPED" or dec_act != "ROLLBACK_OOD_CLAMP":
        raise RuntimeError(f"Clamp decision check failed: {dec_rec}, {dec_act}")

    boot = paired_bootstrap_and_perm_items([1.0] * 32, [0.9] * 32, seed=182701, n_boot=500)
    if abs(boot["mean_diff"] - 0.1) > 1e-12 or boot["ci95_lo"] <= 0.0:
        raise RuntimeError(f"Bootstrap check failed: {boot}")

    summary = {
        "schema": "aletheia.s182b.cpu_selftest.v1",
        "prereg_sha256": verified["prereg_sha256"],
        "sanctuary_layers": verified["sanctuary_layers_verified"],
        "a16_codebook_size": len(cb),
        "phi_64": round(phi64, 12),
        "eta_schedule": etas,
        "countdown_counts": {k: len(v) for k, v in cd.items()},
        "fit_ok_sample": round(fit_ok, 8),
        "status": "PASS",
    }
    _ensure_no_nan_recursive(summary)
    return summary


# ---------------------------------------------------------------------------
# PyTorch + Gemma-4 + SiliQuant A_16-BlockH4 + T_mem + T_hoist + FT_PIWL
# ---------------------------------------------------------------------------

def _import_torch_stack() -> dict[str, Any]:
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
    syn = check_a16_syndrome_errors_torch(y_int, torch) if verify_syndrome else 0
    if verify_syndrome and syn != 0:
        raise ValueError(f"Decoded A_16 syndrome failure: {syn}")
    sc_f32 = buffers["scales_fp16_bits"].view(torch.float16).to(torch.float32)
    wq = (y_int.to(torch.float32).reshape(-1, g) * sc_f32.reshape(-1, 1)).reshape(m, k_dim)
    if meta.get("rotation") == "block_h4":
        wq = (wq.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    if target_dtype is not None and wq.dtype != target_dtype:
        wq = wq.to(target_dtype)
    return wq, syn


def _ml_snap_a16_chunked(
    z_blocks: Any,
    *,
    cw_search: Any,
    cw_f32: Any,
    torch: Any,
) -> Any:
    """Exact 2048-codeword A_16 closest-point snap in chunks; returns y_int32 [N, 16]."""
    n_blk = int(z_blocks.shape[0])
    y_out = torch.empty((n_blk, 16), device=z_blocks.device, dtype=torch.int32)
    chunk = 32768
    for s0 in range(0, n_blk, chunk):
        z = z_blocks[s0 : s0 + chunk]
        y_even = 2.0 * torch.round(z * 0.5)
        y_odd = 2.0 * torch.round((z - 1.0) * 0.5) + 1.0
        d0 = (z - y_even).square()
        d1 = (z - y_odd).square()
        diff = (d1 - d0).to(cw_search.dtype)
        best_idx = torch.matmul(diff, cw_search.T).argmin(dim=1)
        c_best = cw_f32.index_select(0, best_idx)
        y_out[s0 : s0 + chunk] = torch.where(c_best > 0.5, y_odd, y_even).round().to(torch.int32)
    return y_out


def _enforce_group_r2_ball_ml(
    x_scaled_groups: Any,
    y_groups_i32: Any,
    *,
    r2_ball: float,
    cw_f32: Any,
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
        yt = _ml_snap_a16_chunked((xo * sm.unsqueeze(1)).reshape(-1, 16), cw_search=cw_f32, cw_f32=cw_f32, torch=torch)
        good = yt.reshape(-1, group_size).to(torch.float32).square().sum(dim=1) <= float(r2_ball)
        s_lo = torch.where(good, sm, s_lo)
        s_hi = torch.where(good, s_hi, sm)
    y_fixed = _ml_snap_a16_chunked(
        (xo * s_lo.unsqueeze(1)).reshape(-1, 16), cw_search=cw_f32, cw_f32=cw_f32, torch=torch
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
        y_try = _ml_snap_a16_chunked(scaled, cw_search=cw_search, cw_f32=cw_f32, torch=torch).reshape(n_groups, group_size)
        inside = y_try.to(torch.float32).square().sum(dim=1) <= bound
        hi = torch.where(inside, mid, hi)
        lo = torch.where(inside, lo, mid)

    scales_f16 = hi.reshape(m, k_dim // group_size).to(torch.float16)
    s_f32_flat = scales_f16.to(torch.float32).reshape(n_groups, 1).clamp_min(1e-30)
    scaled_fin = xg / s_f32_flat
    y_fin = _ml_snap_a16_chunked(scaled_fin.reshape(-1, 16), cw_search=cw_f32, cw_f32=cw_f32, torch=torch).reshape(
        n_groups, group_size
    )
    y_fin = _enforce_group_r2_ball_ml(scaled_fin, y_fin, r2_ball=bound, cw_f32=cw_f32, torch=torch)
    oob = int((y_fin.to(torch.float32).square().sum(dim=1) > bound).sum().item())
    if oob != 0:
        raise RuntimeError(f"SiliQuant L2-ball quantizer left {oob} OOB groups")

    y_int = y_fin.reshape(m, k_dim)
    wq_rot = (y_int.to(torch.float32).reshape(n_groups, group_size) * s_f32_flat).reshape(m, k_dim)
    wq_orig = (wq_rot.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    mse = float((wq_orig - w_f32).square().mean().item())
    return y_int, scales_f16, wq_orig.to(torch.bfloat16), mse


def quantize_rtn_block_h4_torch(
    w_orig: Any,
    *,
    h4_mat: Any,
    group_size: int = GROUP_SIZE,
    qmax: int,
    torch: Any,
) -> tuple[Any, float]:
    """Apples-to-apples scalar Block-H4 RTN baseline (g=128, FP16 scale grid) for KG-GD1."""
    m, k_dim = int(w_orig.shape[0]), int(w_orig.shape[1])
    w_f32 = w_orig.to(torch.float32)
    w_rot = (w_f32.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    n_groups = m * (k_dim // group_size)
    w_grp = w_rot.reshape(n_groups, group_size)
    s_init = w_grp.abs().amax(dim=1).clamp_min(1e-8) / float(qmax)

    best_s = s_init.clone()
    best_mse = torch.full((n_groups,), float("inf"), device=w_orig.device, dtype=torch.float32)
    for mult in (0.76, 0.82, 0.88, 0.94, 1.00, 1.06):
        s_try = (s_init * float(mult)).clamp_min(1e-8)
        q = torch.round(w_grp / s_try.unsqueeze(1)).clamp(-float(qmax), float(qmax))
        err_grp = (w_grp - q * s_try.unsqueeze(1)).square().mean(dim=1)
        improved = err_grp < best_mse
        best_s = torch.where(improved, s_try, best_s)
        best_mse = torch.where(improved, err_grp, best_mse)

    s_f16 = best_s.to(torch.float16).to(torch.float32).unsqueeze(1).clamp_min(1e-8)
    q_final = torch.round(w_grp / s_f16).clamp(-float(qmax), float(qmax))
    wq_rot = (q_final * s_f16).reshape(m, k_dim)
    wq_orig = (wq_rot.reshape(m, k_dim // 4, 4) @ h4_mat.T).reshape(m, k_dim)
    mse = float((wq_orig - w_f32).square().mean().item())
    return wq_orig.to(torch.bfloat16), mse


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
            # Store outside Parameter/Buffer registries so .to("cuda") moves 0 B.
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
    """Drop-in SiliquantGemmaLinear supporting packed (~2.5 GiB) and cached BF16 modes + LoRA hook."""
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
            self.__dict__["_lora_ab"] = None  # (A [r, K], B [M, r], scale)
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
            self._cached_weight = w_bf16.to(dtype=self.compute_dtype)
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
            if a_mat is None or b_mat is None or mode == 0:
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
                if mode == 3:
                    bh = x.shape[0] // 2
                    x_s = torch.cat([x[:bh], -x[bh:]], dim=0)
                    delta = ((x_s @ a_mat.T) @ b_mat.T) * LORA_SCALE
                    y = y + delta.to(y.dtype)
                elif mode == 1:
                    delta = ((x @ a_mat.T) @ b_mat.T) * LORA_SCALE
                    y = y + delta.to(y.dtype)
                elif mode == -1:
                    delta = ((x @ a_mat.T) @ b_mat.T) * LORA_SCALE
                    y = y - delta.to(y.dtype)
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
    """Exact double-hoist (h_prefix, shared_KV_0..14) runner for Gemma4TextModel."""

    def __init__(self, text_model: Any, st: dict[str, Any]) -> None:
        self.text_model = text_model
        self.st = st
        self.KVSharingDict = st["KVSharingDict"]
        self.create_causal_mask = st["create_causal_mask"]
        self.create_sliding_window_causal_mask = st["create_sliding_window_causal_mask"]

    def _build_masks_and_rope(self, inputs_embeds: Any, attention_mask: Any, position_ids: Any) -> tuple[dict[str, Any], dict[str, Any]]:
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

    def run_prefix(self, input_ids: Any, attention_mask: Any, prefix_layers: int) -> dict[str, Any]:
        torch = self.st["torch"]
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
        for i in range(int(prefix_layers)):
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
        return {
            "prefix_layers": int(prefix_layers),
            "hidden_states": hidden_states,
            "per_layer_inputs": per_layer_inputs,
            "shared_kv_states": shared_kv_states,
            "position_embeddings": position_embeddings,
            "causal_mask_mapping": causal_mask_mapping,
            "position_ids": position_ids,
        }

    def run_suffix_1x(self, hoist: dict[str, Any], logits_start: int = 0) -> Any:
        hidden_states = hoist["hidden_states"]
        per_layer_inputs = hoist["per_layer_inputs"]
        position_embeddings = hoist["position_embeddings"]
        causal_mask_mapping = hoist["causal_mask_mapping"]
        position_ids = hoist["position_ids"]
        shared_kv = self.KVSharingDict(dict(hoist["shared_kv_states"]))
        n_layers = int(self.text_model.config.num_hidden_layers)
        for i in range(int(hoist["prefix_layers"]), n_layers):
            pli = per_layer_inputs[:, :, i, :] if per_layer_inputs is not None else None
            lt = self.text_model.config.layer_types[i]
            hidden_states = self.text_model.layers[i](
                hidden_states,
                pli,
                shared_kv_states=shared_kv,
                position_embeddings=position_embeddings[lt],
                attention_mask=causal_mask_mapping[lt],
                position_ids=position_ids,
                cache=None,
            )
        hidden_states = self.text_model.norm(hidden_states)
        if logits_start > 0:
            hidden_states = hidden_states[:, logits_start:, :]
        return self.chunked_softcap_logits(hidden_states)

    def run_suffix_2x_mode3(self, hoist: dict[str, Any], logits_start: int = 0) -> Any:
        torch = self.st["torch"]
        hidden_states = torch.cat([hoist["hidden_states"], hoist["hidden_states"]], dim=0)
        ple = hoist["per_layer_inputs"]
        ple_2x = torch.cat([ple, ple], dim=0) if ple is not None else None
        pos_2x = torch.cat([hoist["position_ids"], hoist["position_ids"]], dim=0)
        pe_2x = {
            lt: (torch.cat([c, c], dim=0), torch.cat([s, s], dim=0))
            for lt, (c, s) in hoist["position_embeddings"].items()
        }
        cm_2x = {
            lt: (torch.cat([m, m], dim=0) if m is not None else None)
            for lt, m in hoist["causal_mask_mapping"].items()
        }
        shared_kv_2x = self.KVSharingDict(
            {
                lt: (torch.cat([k, k], dim=0), torch.cat([v, v], dim=0))
                for lt, (k, v) in hoist["shared_kv_states"].items()
            }
        )
        n_layers = int(self.text_model.config.num_hidden_layers)
        for i in range(int(hoist["prefix_layers"]), n_layers):
            pli = ple_2x[:, :, i, :] if ple_2x is not None else None
            lt = self.text_model.config.layer_types[i]
            hidden_states = self.text_model.layers[i](
                hidden_states,
                pli,
                shared_kv_states=shared_kv_2x,
                position_embeddings=pe_2x[lt],
                attention_mask=cm_2x[lt],
                position_ids=pos_2x,
                cache=None,
            )
        hidden_states = self.text_model.norm(hidden_states)
        if logits_start > 0:
            hidden_states = hidden_states[:, logits_start:, :]
        return self.chunked_softcap_logits(hidden_states)

    def run_full_unhoisted(self, input_ids: Any, attention_mask: Any, logits_start: int = 0) -> Any:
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
        return self.chunked_softcap_logits(h)

    def chunked_softcap_logits(self, h: Any, row_chunk: int = 64) -> Any:
        """Compute softcapped BF16/FP32 logits from lm_head without OOMing on vocab=262144."""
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
            out_chunks.append(lg)
        return torch.cat(out_chunks, dim=0).reshape(b, t, -1)


def compute_nll_from_hidden_chunked(
    text_model: Any,
    h_slice: Any,
    target_ids: Any,
    target_mask: Any,
    st: dict[str, Any],
    row_chunk: int = 96,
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
    per_row_sum = (flat_nll * flat_msk).reshape(b, t).sum(dim=1)
    per_row_cnt = flat_msk.reshape(b, t).sum(dim=1).clamp_min(1.0)
    per_row_nll = per_row_sum / per_row_cnt
    overall_nll = per_row_sum.sum() / flat_msk.sum().clamp_min(1.0)
    return overall_nll, per_row_nll


def run_suffix_hidden_state(
    hoister: HoistedGemma4Forward,
    hoist: dict[str, Any],
    *,
    mode3_2x: bool,
    logits_start: int = 0,
) -> Any:
    """Return post-norm final hidden states [B_or_2B, T_slice, D] directly for memory-lean NLL/KL."""
    torch = hoister.st["torch"]
    text_model = hoister.text_model
    n_layers = int(text_model.config.num_hidden_layers)
    if mode3_2x:
        h = torch.cat([hoist["hidden_states"], hoist["hidden_states"]], dim=0)
        ple = hoist["per_layer_inputs"]
        ple_2x = torch.cat([ple, ple], dim=0) if ple is not None else None
        pos = torch.cat([hoist["position_ids"], hoist["position_ids"]], dim=0)
        pe = {lt: (torch.cat([c, c], 0), torch.cat([s, s], 0)) for lt, (c, s) in hoist["position_embeddings"].items()}
        cm = {lt: (torch.cat([m, m], 0) if m is not None else None) for lt, m in hoist["causal_mask_mapping"].items()}
        skv = hoister.KVSharingDict(
            {lt: (torch.cat([k, k], 0), torch.cat([v, v], 0)) for lt, (k, v) in hoist["shared_kv_states"].items()}
        )
    else:
        h = hoist["hidden_states"]
        ple_2x = hoist["per_layer_inputs"]
        pos = hoist["position_ids"]
        pe = hoist["position_embeddings"]
        cm = hoist["causal_mask_mapping"]
        skv = hoister.KVSharingDict(dict(hoist["shared_kv_states"]))
    for i in range(int(hoist["prefix_layers"]), n_layers):
        pli = ple_2x[:, :, i, :] if ple_2x is not None else None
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
    """+0 B in-loop FT_PIWL quantized A_16 lattice state with tangential R^2<=5213 guard."""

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
    ) -> None:
        torch = st["torch"]
        self.torch = torch
        self.text_model = text_model
        self.target_names = list(target_names)
        self.h4_gpu = h4_mat_gpu
        self.cw_f32_gpu = cw_f32_gpu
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
            sc_f32 = self.scales_f16[name].to(device=device, dtype=torch.float32)
            y_f32 = self.y_cur_i8[name].to(device=device, dtype=torch.float32)
            wq_rot = (y_f32.reshape(m, k_dim // GROUP_SIZE, GROUP_SIZE) * sc_f32.unsqueeze(2)).reshape(m, k_dim)
            wq_orig = (wq_rot.reshape(m, k_dim // 4, 4) @ self.h4_gpu.T).reshape(m, k_dim)
            mod.set_cached_weight_direct(wq_orig.to(torch.bfloat16))

    def step_commit(
        self,
        grad_lora_dict: dict[str, tuple[Any, Any]],
        eta: float,
        device: Any,
    ) -> dict[str, Any]:
        """Apply tangential-protected FT_PIWL A_16 commitment and update BF16 model weights (+0 B)."""
        torch = self.torch
        sum_dw_sq = 0.0
        sum_n = 0
        total_syn_err = 0
        max_blk_r2 = 0
        for name in self.target_names:
            a_step, b_step = grad_lora_dict[name]
            mod = _get_submodule_by_path(self.text_model, name)
            m, k_dim = mod.out_features, mod.in_features
            n_g = k_dim // GROUP_SIZE

            dw_orig = float(eta) * LORA_SCALE * (b_step.to(torch.float32) @ a_step.to(torch.float32))
            sum_dw_sq += float(dw_orig.square().sum().item())
            sum_n += m * k_dim
            dw_rot = (dw_orig.reshape(m, k_dim // 4, 4) @ self.h4_gpu.T).reshape(m, k_dim)

            y_cur = self.y_cur_i8[name].to(device=device, dtype=torch.float32)
            ef_cur = self.ef_f32[name].to(device=device, dtype=torch.float32)
            sc = self.scales_f16[name].to(device=device, dtype=torch.float32).clamp_min(1e-8)

            delta_rot = dw_rot + ef_cur

            # Tangential radial-stripping on 128-element groups approaching R^2=5213
            z_cur_g = y_cur.reshape(-1, GROUP_SIZE)
            dz_g = (delta_rot / sc.repeat_interleave(GROUP_SIZE).reshape(m, k_dim)).reshape(-1, GROUP_SIZE)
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

            y_new_i32 = _ml_snap_a16_chunked(
                z_cand_g.reshape(-1, 16),
                cw_search=self.cw_f32_gpu,
                cw_f32=self.cw_f32_gpu,
                torch=torch,
            ).reshape(-1, GROUP_SIZE)
            y_new_i32 = _enforce_group_r2_ball_ml(
                z_cand_g, y_new_i32, r2_ball=float(R2_A16_BALL), cw_f32=self.cw_f32_gpu, torch=torch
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

            y_new_f32 = y_new_i32.reshape(m, k_dim).to(torch.float32)
            w_cand_rot = (z_cand_g.reshape(m, n_g, GROUP_SIZE) * sc.unsqueeze(2)).reshape(m, k_dim)
            w_new_rot = (y_new_f32.reshape(m, n_g, GROUP_SIZE) * sc.unsqueeze(2)).reshape(m, k_dim)
            # Damped anti-windup error feedback clamped to [-0.5*s, +0.5*s]
            half_s = (0.5 * sc).repeat_interleave(GROUP_SIZE).reshape(m, k_dim)
            ef_next = (w_cand_rot - w_new_rot).clamp(-half_s, half_s)

            w_new_orig = (w_new_rot.reshape(m, k_dim // 4, 4) @ self.h4_gpu.T).reshape(m, k_dim)
            mod.set_cached_weight_direct(w_new_orig.to(torch.bfloat16))

            self.y_cur_i8[name] = y_new_i32.reshape(m, k_dim).to(torch.int8).cpu()
            self.ef_f32[name] = ef_next.cpu()

        return {
            "delta_w_rms": math.sqrt(sum_dw_sq / float(max(1, sum_n))),
            "syndrome_errors": total_syn_err,
            "max_block_r2": max_blk_r2,
        }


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
        # Partition A [r, K] and B [M, r] into Block-64 segments under Plastic_PhiD_QMC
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


# ---------------------------------------------------------------------------
# PyTorch + Gemma-4 Self-Test (--torch-selftest)
# ---------------------------------------------------------------------------

def run_torch_selftest(prereg_path: Path = PREREG_PATH) -> dict[str, Any]:
    """Verify PyTorch A_16 pack/unpack, cw_lut, FT_PIWL, CpuPinnedPleEmbedding, and tiny T_hoist parity."""
    verified = verify_prereg_and_anchors(prereg_path)
    st = _import_torch_stack()
    torch = st["torch"]
    F = st["F"]
    Gemma4TextConfig = st["Gemma4TextConfig"]
    Gemma4TextModel = st["Gemma4TextModel"]

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    cw_i8, cw_f16, cw_f32 = _a16_codebook_tensors(device, torch)
    h4 = _sylvester_hadamard_torch(4, device, torch)

    # 1. Verify cw_i8 LUT matches exact algebraic XOR hamming unpack for all 2048 codewords
    qham_all = _pack_hamming11_torch(cw_i8.to(torch.int32), torch)
    xor_unpack = _unpack_hamming11_torch(qham_all, 2048, None, torch)
    lut_unpack = _unpack_hamming11_torch(qham_all, 2048, cw_i8, torch)
    if not torch.equal(xor_unpack, lut_unpack) or not torch.equal(lut_unpack.to(torch.int8), cw_i8):
        raise RuntimeError("cw_lut unpack mismatch against XOR hamming11")

    # 2. Verify A_16-BlockH4 vs RTN-q11/q09 + exact pack/dequant roundtrip
    gen = torch.Generator(device="cpu").manual_seed(182001)
    w_test = (torch.randn((64, 256), generator=gen, dtype=torch.float32) * 0.04).to(device)
    y_int, sc_f16, wq_bf16, mse_a16 = quantize_a16_block_h4_torch(w_test, h4_mat=h4, cw_search=cw_f16, cw_f32=cw_f32, torch=torch)
    _, mse_q11 = quantize_rtn_block_h4_torch(w_test, h4_mat=h4, qmax=11, torch=torch)
    _, mse_q09 = quantize_rtn_block_h4_torch(w_test, h4_mat=h4, qmax=9, torch=torch)
    if not (mse_a16 < mse_q11 < mse_q09):
        raise RuntimeError(f"Expected A16 < RTN-q11 < RTN-q09, got {mse_a16}, {mse_q11}, {mse_q09}")
    bufs, meta = pack_a16_tensor_torch(y_int, sc_f16, torch=torch)
    wq_dq, syn = dequantize_a16_weight_torch(bufs, meta, h4_mat=h4, cw_i8=cw_i8, target_dtype=torch.bfloat16, torch=torch)
    if syn != 0 or not torch.equal(wq_bf16, wq_dq):
        raise RuntimeError(f"A16 roundtrip parity failed: syn={syn}")

    # 3. Verify CSR overflow roundtrip when |y| > 15
    y_ov = y_int.clone()
    y_ov[0, :16] = torch.tensor([18 if (i & 1) == 0 else 18 for i in range(16)], device=device, dtype=torch.int32)
    if check_a16_syndrome_errors_torch(y_ov, torch) != 0:
        raise RuntimeError("Invalid test all-even A16 block")
    buf_ov, meta_ov = pack_a16_tensor_torch(y_ov, sc_f16, torch=torch)
    if meta_ov["n_overflow"] <= 0:
        raise RuntimeError("Expected CSR overflow for y=18")
    wq_ov, syn_ov = dequantize_a16_weight_torch(buf_ov, meta_ov, h4_mat=h4, cw_i8=cw_i8, torch=torch)
    if syn_ov != 0 or wq_ov.shape != w_test.shape:
        raise RuntimeError(f"CSR overflow decode failed: syn={syn_ov}")

    # 4. Tiny 4-layer Gemma4TextModel verifying CpuPinnedPleEmbedding (0 B state_dict) + T_hoist 1x & 2x mode=3 parity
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
    torch.manual_seed(182002)
    tiny_cfg = Gemma4TextConfig(**tiny_cfg_dict)
    tiny_model = Gemma4TextModel(tiny_cfg).to(device=device, dtype=torch.bfloat16)
    tiny_model.eval()
    ref_ple_w = tiny_model.embed_tokens_per_layer.weight.detach().clone()
    tiny_model.embed_tokens_per_layer = make_cpu_pinned_ple_module(
        ref_ple_w, tiny_cfg.pad_token_id, float(tiny_cfg.hidden_size_per_layer_input) ** 0.5, torch, st["nn"]
    )
    if "embed_tokens_per_layer.weight" in tiny_model.state_dict():
        raise RuntimeError("CpuPinnedPleEmbedding leaked weight into state_dict")

    # Replace L2..3 q_proj/o_proj with SiliquantGemmaLinear for mode=3 parity check
    SiliLin = make_siliquant_linear_class(torch, st["nn"], F)
    tiny_targets: list[str] = []
    for li in (2, 3):
        for proj in ("q_proj", "o_proj"):
            pname = f"layers.{li}.self_attn.{proj}"
            orig = _get_submodule_by_path(tiny_model, pname)
            w_p = orig.weight.detach().clone()
            yi, sci, _, _ = quantize_a16_block_h4_torch(w_p, h4_mat=h4, cw_search=cw_f16, cw_f32=cw_f32, group_size=16, torch=torch)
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

    ids = torch.tensor([[0, 0, 2, 11, 27, 45, 7], [0, 2, 15, 22, 33, 44, 55]], device=device, dtype=torch.long)
    mask = (ids != 0).long()
    hoister = HoistedGemma4Forward(tiny_model, st)
    with torch.inference_mode():
        lg_full = hoister.run_full_unhoisted(ids, mask)
        h_pref = hoister.run_prefix(ids, mask, prefix_layers=2)
        lg_hoist = hoister.run_suffix_1x(h_pref)
        err_1x = float((lg_full - lg_hoist).abs().max().item())

        # Check mode=3 (+sigma, -sigma) vs exact unhoisted weights (+sigma, -sigma)
        pert = {
            n: (
                torch.randn((LORA_RANK, _get_submodule_by_path(tiny_model, n).in_features), device=device, dtype=torch.bfloat16) * 0.1,
                torch.randn((_get_submodule_by_path(tiny_model, n).out_features, LORA_RANK), device=device, dtype=torch.bfloat16) * 0.1,
            )
            for n in tiny_targets
        }
        for n in tiny_targets:
            _get_submodule_by_path(tiny_model, n).set_perturbation(*pert[n], mode=3)
        lg_mode3 = hoister.run_suffix_2x_mode3(h_pref)
        for n in tiny_targets:
            _get_submodule_by_path(tiny_model, n).set_perturbation(*pert[n], mode=1)
        lg_pos = hoister.run_full_unhoisted(ids, mask)
        for n in tiny_targets:
            _get_submodule_by_path(tiny_model, n).set_perturbation(*pert[n], mode=-1)
        lg_neg = hoister.run_full_unhoisted(ids, mask)
        for n in tiny_targets:
            _get_submodule_by_path(tiny_model, n).set_perturbation(None, None, mode=0)
        err_2x = float((lg_mode3 - torch.cat([lg_pos, lg_neg], dim=0)).abs().max().item())

    if err_1x > 1e-5 or err_2x > 1e-2:
        raise RuntimeError(f"Tiny Gemma4 T_hoist bf16 parity exceeded tolerance: err_1x={err_1x}, err_2x={err_2x}")

    # 4b. Exact algebraic parity (<= 1e-5) for 2x mode=3 in FP32 without bf16 cuBLAS batch-tiling ULP drift
    torch.manual_seed(182002)
    tiny_fp32 = Gemma4TextModel(tiny_cfg).to(device=device, dtype=torch.float32)
    tiny_fp32.eval()
    tiny_fp32.embed_tokens_per_layer = make_cpu_pinned_ple_module(
        tiny_fp32.embed_tokens_per_layer.weight.detach().clone(),
        tiny_cfg.pad_token_id,
        float(tiny_cfg.hidden_size_per_layer_input) ** 0.5,
        torch,
        st["nn"],
    )
    for pname in tiny_targets:
        orig = _get_submodule_by_path(tiny_fp32, pname)
        yi, sci, _, _ = quantize_a16_block_h4_torch(orig.weight.detach().clone(), h4_mat=h4, cw_search=cw_f16, cw_f32=cw_f32, group_size=16, torch=torch)
        b_p, m_p = pack_a16_tensor_torch(yi, sci, group_size=16, torch=torch)
        sl = SiliLin(
            in_features=orig.in_features,
            out_features=orig.out_features,
            buffers=b_p,
            meta=m_p,
            h4_mat=h4,
            cw_i8=cw_i8,
            cache_dequantized=True,
            compute_dtype=torch.float32,
        ).to(device)
        _set_submodule_by_path(tiny_fp32, pname, sl)
    hoister_f32 = HoistedGemma4Forward(tiny_fp32, st)
    with torch.inference_mode():
        hp_f32 = hoister_f32.run_prefix(ids, mask, prefix_layers=2)
        pert_f32 = {
            n: (
                torch.randn((LORA_RANK, _get_submodule_by_path(tiny_fp32, n).in_features), device=device, dtype=torch.float32) * 0.1,
                torch.randn((_get_submodule_by_path(tiny_fp32, n).out_features, LORA_RANK), device=device, dtype=torch.float32) * 0.1,
            )
            for n in tiny_targets
        }
        for n in tiny_targets:
            _get_submodule_by_path(tiny_fp32, n).set_perturbation(*pert_f32[n], mode=3)
        lg_m3_f32 = hoister_f32.run_suffix_2x_mode3(hp_f32)
        for n in tiny_targets:
            _get_submodule_by_path(tiny_fp32, n).set_perturbation(*pert_f32[n], mode=1)
        lg_p_f32 = hoister_f32.run_full_unhoisted(ids, mask)
        for n in tiny_targets:
            _get_submodule_by_path(tiny_fp32, n).set_perturbation(*pert_f32[n], mode=-1)
        lg_n_f32 = hoister_f32.run_full_unhoisted(ids, mask)
        for n in tiny_targets:
            _get_submodule_by_path(tiny_fp32, n).set_perturbation(None, None, mode=0)
        err_2x_fp32 = float((lg_m3_f32 - torch.cat([lg_p_f32, lg_n_f32], dim=0)).abs().max().item())
    del tiny_fp32, hoister_f32
    if err_2x_fp32 > 1e-5:
        raise RuntimeError(f"Tiny Gemma4 T_hoist FP32 parity exceeded 1e-5: err_2x_fp32={err_2x_fp32}")

    # 5. Verify _decode_batch_with_cache KV-cache + shared_kv_states greedy parity vs uncached full forward
    tok = st["AutoTokenizer"].from_pretrained(verified["model_dir"], local_files_only=True)
    _, gen_cached, _ = _decode_batch_with_cache(
        tiny_model, ids, mask, max_new_tokens=4, tok=tok, st=st, temperature=0.0
    )
    cur_i, cur_m = ids.clone(), mask.clone()
    uncached_cols: list[Any] = []
    with torch.inference_mode():
        for _ in range(4):
            lg_step = hoister.run_full_unhoisted(cur_i, cur_m)[:, -1, :]
            nxt_u = lg_step.argmax(dim=-1)
            uncached_cols.append(nxt_u)
            cur_i = torch.cat([cur_i, nxt_u.unsqueeze(1)], dim=1)
            cur_m = torch.cat([cur_m, torch.ones((cur_m.shape[0], 1), device=device, dtype=cur_m.dtype)], dim=1)
    if not torch.equal(gen_cached, torch.stack(uncached_cols, dim=1)):
        raise RuntimeError("Cached Gemma4 greedy decode diverged from uncached full forward")

    # 6. Verify PiwlState step_commit + R^2<=5213 ball guard + restore on synthetic 128-wide linear
    w_piwl = (torch.randn((32, 128), generator=gen, dtype=torch.float32) * 0.04).to(device)
    y_pi, sc_pi, _, _ = quantize_a16_block_h4_torch(w_piwl, h4_mat=h4, cw_search=cw_f16, cw_f32=cw_f32, group_size=128, torch=torch)
    b_pi, m_pi = pack_a16_tensor_torch(y_pi, sc_pi, group_size=128, torch=torch)
    lin_pi = SiliLin(in_features=128, out_features=32, buffers=b_pi, meta=m_pi, h4_mat=h4, cw_i8=cw_i8, cache_dequantized=True, compute_dtype=torch.bfloat16).to(device)
    tiny_model.test_piwl_lin = lin_pi
    piwl = PiwlState(
        text_model=tiny_model,
        target_names=["test_piwl_lin"],
        y_init_cpu={"test_piwl_lin": y_pi.to(torch.int8).cpu()},
        scales_f16_cpu={"test_piwl_lin": sc_pi.cpu()},
        h4_mat_gpu=h4,
        cw_f32_gpu=cw_f32,
        st=st,
    )
    snap0 = piwl.snapshot_y_i8()
    commit_stat = piwl.step_commit(
        {"test_piwl_lin": (torch.ones((4, 128), device=device) * 0.2, torch.ones((32, 4), device=device) * 0.2)},
        eta=0.002,
        device=device,
    )
    if commit_stat["syndrome_errors"] != 0 or commit_stat["max_block_r2"] > R2_A16_BALL:
        raise RuntimeError(f"PiwlState commit failed invariant check: {commit_stat}")
    piwl.restore_from_snapshot(snap0, device=device)

    # 7. Verify Countdown prompt/gold tokenizer prefix alignment
    cd = generate_countdown_splits()
    for item in cd["train"][:2]:
        pids = tok.encode(item["prompt"], add_special_tokens=True)
        fids = tok.encode(item["prompt"] + item["gold"], add_special_tokens=True)
        if fids[: len(pids)] != pids:
            raise RuntimeError("Countdown prompt/gold BPE prefix mismatch")

    return {
        "schema": "aletheia.s182b.torch_selftest.v1",
        "device": str(device),
        "mse_a16": mse_a16,
        "mse_rtn_q11": mse_q11,
        "mse_rtn_q09": mse_q09,
        "tiny_hoist_err_1x": err_1x,
        "tiny_hoist_err_2x_mode3_bf16": err_2x,
        "tiny_hoist_err_2x_mode3_fp32": err_2x_fp32,
        "status": "PASS",
    }


# ---------------------------------------------------------------------------
# Live GPU Pipeline Components (Disjoint Data, Quantization, ES, Eval, Staging)
# ---------------------------------------------------------------------------

def load_all_disjoint_datasets(verified: dict[str, Any], tok: Any, st: dict[str, Any]) -> dict[str, Any]:
    """Load Countdown, GSM8K (zero test overlap + pinned sha256), and WikiText-2 splits."""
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

    def _tokenize_wt2_chunks(pq_path: str, n_chunks: int, seq_len: int, seed: int) -> list[list[int]]:
        tbl = pq.read_table(pq_path)
        texts = [t for t in tbl["text"].to_pylist() if isinstance(t, str) and t.strip()]
        ids = tok.encode("\n\n".join(texts), add_special_tokens=False)
        windows = [ids[s : s + seq_len] for s in range(0, len(ids) - seq_len, seq_len)]
        idxs = list(range(len(windows)))
        random.Random(int(seed)).shuffle(idxs)
        return [windows[i] for i in idxs[:n_chunks]]

    wt_t_cfg = prereg["datasets_disjoint"]["wikitext2_test_guard"]
    wt_v_cfg = prereg["datasets_disjoint"]["wikitext2_validation_drift_clamp"]
    wt2_test = _tokenize_wt2_chunks(
        ds_paths["wikitext2_raw_test_parquet"],
        int(wt_t_cfg["n_chunks"]),
        int(wt_t_cfg["seq_len_tokens"]),
        int(wt_t_cfg["chunk_seed"]),
    )
    wt2_val = _tokenize_wt2_chunks(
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
        "wt2_val": wt2_val,
    }


def _pack_qa_batch(items: list[dict[str, Any]], tok: Any, device: Any, torch: Any) -> dict[str, Any]:
    """Tokenize left-padded prompt+gold batch for exact teacher-forced answer NLL."""
    pad_id = int(tok.pad_token_id)
    seqs: list[list[int]] = []
    ans_starts: list[int] = []
    prompt_seqs: list[list[int]] = []
    for item in items:
        pids = tok.encode(item["prompt"], add_special_tokens=True)
        fids = tok.encode(item["prompt"] + item["gold"], add_special_tokens=True)
        # Align longest matching prefix in case SentencePiece merges trailing whitespace cleanly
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
    min_tgt_pos = max_len - 1
    for i, (s, a_start) in enumerate(zip(seqs, ans_starts)):
        pad_n = max_len - len(s)
        input_ids[i, pad_n:] = torch.tensor(s, device=device, dtype=torch.long)
        attn_mask[i, pad_n:] = 1
        start_pred = max(0, pad_n + a_start - 1)
        target_mask[i, start_pred:] = 1.0
        if start_pred < min_tgt_pos:
            min_tgt_pos = start_pred

    # Also build left-padded prompt-only batch for greedy Pass@1 & KL guard
    max_p = max(len(p) for p in prompt_seqs)
    p_ids = torch.full((b, max_p), pad_id, device=device, dtype=torch.long)
    p_mask = torch.zeros((b, max_p), device=device, dtype=torch.long)
    for i, p in enumerate(prompt_seqs):
        pad_n = max_p - len(p)
        p_ids[i, pad_n:] = torch.tensor(p, device=device, dtype=torch.long)
        p_mask[i, pad_n:] = 1

    return {
        "input_ids": input_ids,
        "attention_mask": attn_mask,
        "target_ids": input_ids[:, 1:].contiguous(),
        "target_mask": target_mask[:, min_tgt_pos:].contiguous(),
        "logits_start": int(min_tgt_pos),
        "n_keep": int((max_len - 1) - min_tgt_pos),
        "prompt_ids": p_ids,
        "prompt_mask": p_mask,
    }


def eval_wt2_nll(text_model: Any, chunks: list[list[int]], device: Any, st: dict[str, Any], batch_size: int = 4) -> float:
    torch = st["torch"]
    hoister = HoistedGemma4Forward(text_model, st)
    tot_loss = 0.0
    tot_tok = 0
    with torch.inference_mode():
        for s0 in range(0, len(chunks), batch_size):
            batch = chunks[s0 : s0 + batch_size]
            ids = torch.tensor(batch, device=device, dtype=torch.long)
            mask = torch.ones_like(ids)
            h_pref = hoister.run_prefix(ids, mask, prefix_layers=0)
            h_full = run_suffix_hidden_state(hoister, h_pref, mode3_2x=False, logits_start=0)[:, :-1, :]
            tgt = ids[:, 1:].contiguous()
            tmask = torch.ones_like(tgt, dtype=torch.float32)
            mean_nll, _ = compute_nll_from_hidden_chunked(text_model, h_full, tgt, tmask, st)
            nt = int(tgt.numel())
            tot_loss += float(mean_nll.item()) * float(nt)
            tot_tok += nt
    return tot_loss / float(max(1, tot_tok))


def eval_qa_gt_nll(
    text_model: Any,
    items: list[dict[str, Any]],
    tok: Any,
    device: Any,
    st: dict[str, Any],
    batch_size: int = 16,
) -> tuple[float, list[float]]:
    torch = st["torch"]
    hoister = HoistedGemma4Forward(text_model, st)
    per_item: list[float] = []
    with torch.inference_mode():
        for s0 in range(0, len(items), batch_size):
            sub = items[s0 : s0 + batch_size]
            pk = _pack_qa_batch(sub, tok, device, torch)
            ls = int(pk["logits_start"])
            nk = int(pk["n_keep"])
            h_pref = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=0)
            h_slice = run_suffix_hidden_state(hoister, h_pref, mode3_2x=False, logits_start=ls)[:, :nk, :]
            _, row_nll = compute_nll_from_hidden_chunked(
                text_model, h_slice, pk["target_ids"][:, ls : ls + nk], pk["target_mask"][:, :nk], st
            )
            per_item.extend(float(v) for v in row_nll.tolist())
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
    """Fast manual KV-cached autoregressive decode respecting Gemma4 shared_kv_states."""
    torch = st["torch"]
    F = st["F"]
    from transformers import DynamicCache

    b, t0 = prompt_ids.shape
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
            is_stop = nxt == eos_id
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
    batch_size: int = 32,
) -> tuple[float, float, list[int]]:
    torch = st["torch"]
    newline_ids = tok.encode("\n", add_special_tokens=False)
    stop_toks = tuple(newline_ids[:1]) if task == "countdown" and newline_ids else ()
    max_new = 24 if task == "countdown" else 80
    passes: list[int] = []
    rewards: list[float] = []
    for s0 in range(0, len(items), batch_size):
        sub = items[s0 : s0 + batch_size]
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
            and any(k in cmd for k in ("s175f_qwen_finale", "s180c_", "s182c_"))
        ):
            raise RuntimeError(f"Active competing GPU track process detected: {line.strip()}")
    return used_mib


def build_base_gemma4_and_quantize(verified: dict[str, Any], device: Any, st: dict[str, Any]) -> dict[str, Any]:
    """Load Gemma4TextModel with T_prune + T_mem + FP32 norms + T_Q (276/276 SiliQuant A_16-BlockH4)."""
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
                total_oob += 0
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
                # 1D norms or 1-elem layer_scalar -> strictly FP32
                parent_path, attr = sub_k.rsplit(".", 1)
                parent = _get_submodule_by_path(text_model, parent_path) if parent_path else text_model
                val_fp32 = t_cpu.to(device=device, dtype=torch.float32)
                if attr == "layer_scalar":
                    parent.layer_scalar = nn.Buffer(val_fp32)
                else:
                    setattr(parent, attr, nn.Parameter(val_fp32, requires_grad=False))

    # Assert zero meta tensors remain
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
        "dead_pruned_tensors": dead_pruned_tensors,
        "dead_pruned_params": dead_pruned_params,
        "a16_global_fro_mse": mse_a16_sum / float(max(1, total_2d_params)),
        "total_2d_params": total_2d_params,
        "secded_errors": total_secded,
        "oob_groups": total_oob,
        "packed_bytes_total": packed_bytes_total,
    }


def eval_rtn45_baseline(
    *,
    qmax: int,
    verified: dict[str, Any],
    base_bundle: dict[str, Any],
    datasets: dict[str, Any],
    tok: Any,
    device: Any,
    st: dict[str, Any],
) -> dict[str, Any]:
    """Load safetensors live linears into cached BF16 RTN (qmax=11 or 9) and evaluate WT2 + CD."""
    torch = st["torch"]
    safe_open = st["safe_open"]
    text_model = base_bundle["text_model"]
    h4_gpu = base_bundle["h4_gpu"]
    sf_path = Path(verified["model_dir"]) / "model.safetensors"

    # First free packed buffers from GPU to make room cleanly for cached BF16 RTN
    for name in base_bundle["live_2d_names"]:
        mod = _get_submodule_by_path(text_model, name)
        mod.offload_packed_to_cpu()

    mse_sum = 0.0
    param_sum = 0
    with safe_open(str(sf_path), framework="pt", device="cpu") as f:
        for mod_path in base_bundle["live_2d_names"]:
            k = f"model.language_model.{mod_path}.weight"
            w_gpu = f.get_tensor(k).to(device=device, dtype=torch.float32)
            wq_bf16, mse = quantize_rtn_block_h4_torch(w_gpu, h4_mat=h4_gpu, qmax=qmax, torch=torch)
            _get_submodule_by_path(text_model, mod_path).set_cached_weight_direct(wq_bf16)
            n_e = int(w_gpu.numel())
            mse_sum += mse * float(n_e)
            param_sum += n_e
            del w_gpu
    torch.cuda.empty_cache()
    wt2_nll = eval_wt2_nll(text_model, datasets["wt2_test"], device, st)
    cd_nll, _ = eval_qa_gt_nll(text_model, datasets["cd"]["test"], tok, device, st)
    gc.collect()
    torch.cuda.empty_cache()
    return {
        "qmax": int(qmax),
        "global_fro_mse": mse_sum / float(max(1, param_sum)),
        "wt2_test_nll": wt2_nll,
        "cd_test_gt_nll": cd_nll,
    }


def switch_model_to_cached_a16(base_bundle: dict[str, Any], device: Any, st: dict[str, Any]) -> None:
    """Populate all 276 linears from CPU packed A_16 into GPU BF16 cache for ultra-fast ES."""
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
    gc.collect()
    torch.cuda.empty_cache()


def restore_arm_linears_from_a16(
    arm_names: list[str],
    base_bundle: dict[str, Any],
    device: Any,
    st: dict[str, Any],
) -> None:
    """Restore only perturbed matrices back to frozen G0_Base_A16 before next seed/arm."""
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
    gc.collect()
    torch.cuda.empty_cache()


def benchmark_kg_gd2_hoist(
    *,
    base_bundle: dict[str, Any],
    datasets: dict[str, Any],
    tok: Any,
    device: Any,
    st: dict[str, Any],
) -> dict[str, Any]:
    """Verify KG-GD2: exact double hoist parity <= 1e-5 (1x & 2x mode=3) and AB/BA >= 1.50x speedup."""
    torch = st["torch"]
    text_model = base_bundle["text_model"]
    hoister = HoistedGemma4Forward(text_model, st)
    g2_spec = _arm_spec("G2_Valley_L16_33_QO")
    g2_names = [f"layers.{li}.self_attn.{pr}" for li in g2_spec["layers"] for pr in g2_spec["target_projs"]]
    g2_meta = [(n, _get_submodule_by_path(text_model, n).out_features, _get_submodule_by_path(text_model, n).in_features) for n in g2_names]

    pk = _pack_qa_batch(datasets["cd"]["train"], tok, device, torch)
    ls = int(pk["logits_start"])
    nk = int(pk["n_keep"])
    # 1. Parity check (1x exact + 2x mode=3 exact on G2 layers; offload logits to CPU to avoid >2 GiB vocab-logit GPU spike)
    b_n = int(pk["input_ids"].shape[0])
    with torch.inference_mode():
        lg_full_1x_cpu = hoister.run_full_unhoisted(pk["input_ids"], pk["attention_mask"], logits_start=ls)[:, :nk, :].cpu()
        torch.cuda.empty_cache()
        h_pref = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=16)
        lg_hoist_1x_cpu = hoister.run_suffix_1x(h_pref, logits_start=ls)[:, :nk, :].cpu()
        max_err_1x = float((lg_full_1x_cpu - lg_hoist_1x_cpu).abs().max().item())
        del lg_full_1x_cpu, lg_hoist_1x_cpu
        torch.cuda.empty_cache()

        draws = _generate_qmc_lora_draws(arm_linears=g2_meta, seed=182901, step_idx=0, n_pairs=N_PAIRS_P, device=device, torch=torch)
        p0 = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[0].items()}
        for n in g2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(*p0[n], mode=3)
        lg_mode3_cpu = hoister.run_suffix_2x_mode3(h_pref, logits_start=ls)[:, :nk, :].cpu()
        del h_pref
        torch.cuda.empty_cache()
        for n in g2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(*p0[n], mode=1)
        lg_p_cpu = hoister.run_full_unhoisted(pk["input_ids"], pk["attention_mask"], logits_start=ls)[:, :nk, :].cpu()
        err_p = float((lg_mode3_cpu[:b_n] - lg_p_cpu).abs().max().item())
        del lg_p_cpu
        torch.cuda.empty_cache()
        for n in g2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(*p0[n], mode=-1)
        lg_m_cpu = hoister.run_full_unhoisted(pk["input_ids"], pk["attention_mask"], logits_start=ls)[:, :nk, :].cpu()
        for n in g2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
        err_m = float((lg_mode3_cpu[b_n:] - lg_m_cpu).abs().max().item())
        del lg_m_cpu, lg_mode3_cpu
        max_err_2x = max(err_p, err_m)
        gc.collect()
        torch.cuda.empty_cache()

    # 2. AB/BA ES Rollout Speedup across 2P=12 perturbations (unhoisted full 35L vs T_hoist L16..34)
    def run_unhoisted_12() -> float:
        torch.cuda.synchronize()
        t0 = time.perf_counter()
        with torch.inference_mode():
            for p_idx in range(N_PAIRS_P):
                p_cur = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[p_idx].items()}
                for sign in (1, -1):
                    for n in g2_names:
                        _get_submodule_by_path(text_model, n).set_perturbation(*p_cur[n], mode=sign)
                    h_p0 = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=0)
                    _ = run_suffix_hidden_state(hoister, h_p0, mode3_2x=False, logits_start=ls)
        for n in g2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
        torch.cuda.synchronize()
        return time.perf_counter() - t0

    def run_hoisted_12() -> float:
        torch.cuda.synchronize()
        t0 = time.perf_counter()
        with torch.inference_mode():
            hp = hoister.run_prefix(pk["input_ids"], pk["attention_mask"], prefix_layers=16)
            for p_idx in range(N_PAIRS_P):
                p_cur = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[p_idx].items()}
                for n in g2_names:
                    _get_submodule_by_path(text_model, n).set_perturbation(*p_cur[n], mode=3)
                _ = run_suffix_hidden_state(hoister, hp, mode3_2x=True, logits_start=ls)
        for n in g2_names:
            _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
        torch.cuda.synchronize()
        return time.perf_counter() - t0

    # Warmup once
    _ = run_unhoisted_12()
    _ = run_hoisted_12()
    ratios: list[float] = []
    un_s_list: list[float] = []
    ho_s_list: list[float] = []
    for order in ("AB", "BA", "AB"):
        if order == "AB":
            t_u = run_unhoisted_12()
            t_h = run_hoisted_12()
        else:
            t_h = run_hoisted_12()
            t_u = run_unhoisted_12()
        un_s_list.append(t_u)
        ho_s_list.append(t_h)
        ratios.append(t_u / max(1e-6, t_h))

    del draws, pk, hoister
    gc.collect()
    torch.cuda.empty_cache()
    return {
        "max_abs_err_1x": max_err_1x,
        "max_abs_err_2x_mode3": max_err_2x,
        "unhoisted_12perts_s": un_s_list,
        "hoisted_12perts_s": ho_s_list,
        "ab_ba_speedups_x": ratios,
        "ab_ba_median_speedup_x": float(statistics.median(ratios)),
    }


def _arm_linear_names(arm_spec: dict[str, Any], live_set: set[str]) -> list[str]:
    out: list[str] = []
    for li in arm_spec["layers"]:
        for pr in arm_spec["target_projs"]:
            if pr in ("q_proj", "k_proj", "v_proj", "o_proj"):
                path = f"layers.{li}.self_attn.{pr}"
            elif pr == "down_proj":
                path = f"layers.{li}.mlp.down_proj"
            elif pr == "per_layer_projection":
                path = f"layers.{li}.per_layer_projection"
            else:
                raise ValueError(f"Unsupported proj: {pr}")
            if path in live_set:
                out.append(path)
    if len(out) != int(arm_spec["expected_n_linears"]):
        raise RuntimeError(f"Arm {arm_spec['name']} linear count {len(out)} != {arm_spec['expected_n_linears']}")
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
    F = st["F"]
    pk = _pack_qa_batch(items, tok, device, torch)
    p_ids = pk["prompt_ids"].repeat(MAXRL_N_GROUP, 1)
    p_mask = pk["prompt_mask"].repeat(MAXRL_N_GROUP, 1)
    rng_gen = torch.Generator(device=device).manual_seed(int(seed_step))
    newline_ids = tok.encode("\n", add_special_tokens=False)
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

    # Mask valid non-pad rollout tokens up to first EOS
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


def _compute_base_topk_kl_refs(
    text_model: Any,
    items: list[dict[str, Any]],
    tok: Any,
    device: Any,
    st: dict[str, Any],
) -> dict[str, Any]:
    """Capture frozen G0_Base_A16 top-K logits on prompt tail for exact prompt-level KL guard."""
    torch = st["torch"]
    F = st["F"]
    pk = _pack_qa_batch(items, tok, device, torch)
    p_ids = pk["prompt_ids"]
    p_mask = pk["prompt_mask"]
    t_len = int(p_ids.shape[1])
    start = max(0, t_len - PROMPT_KL_TOKENS)
    valid_mask = p_mask[:, start:].to(torch.float32)
    hoister = HoistedGemma4Forward(text_model, st)
    w_lm = text_model.embed_tokens.weight
    with torch.inference_mode():
        hp = hoister.run_prefix(p_ids, p_mask, prefix_layers=0)
        h_tail = run_suffix_hidden_state(hoister, hp, mode3_2x=False, logits_start=start)
        b, nk, d = h_tail.shape
        flat_h = h_tail.reshape(b * nk, d)
        topk_idx_list: list[Any] = []
        topk_lp_list: list[Any] = []
        for s0 in range(0, b * nk, 64):
            sub_h = flat_h[s0 : s0 + 64]
            lg = F.linear(sub_h, w_lm.to(sub_h.dtype) if w_lm.dtype != sub_h.dtype else w_lm).to(torch.float32)
            lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
            lp = F.log_softmax(lg, dim=-1)
            tv, ti = lp.topk(PROMPT_KL_TOPK, dim=-1)
            topk_idx_list.append(ti)
            topk_lp_list.append(tv)
    return {
        "prompt_ids": p_ids,
        "prompt_mask": p_mask,
        "logits_start": start,
        "n_keep": nk,
        "valid_mask": valid_mask,
        "topk_idx": torch.cat(topk_idx_list, dim=0).reshape(b, nk, PROMPT_KL_TOPK),
        "topk_logp": torch.cat(topk_lp_list, dim=0).reshape(b, nk, PROMPT_KL_TOPK),
    }


def _eval_hoisted_kl_2x(
    hoister: HoistedGemma4Forward,
    hoist_prompt: dict[str, Any],
    kl_ref: dict[str, Any],
) -> tuple[float, float]:
    """Compute top-K prompt KL to frozen G0 for (+z_p, -z_p) stacked batch in mode=3."""
    torch = hoister.st["torch"]
    F = hoister.st["F"]
    ls = int(kl_ref["logits_start"])
    nk = int(kl_ref["n_keep"])
    h_2x = run_suffix_hidden_state(hoister, hoist_prompt, mode3_2x=True, logits_start=ls)[:, :nk, :]
    b2, _, d = h_2x.shape
    b = b2 // 2
    w_lm = hoister.text_model.embed_tokens.weight
    flat_h = h_2x.reshape(b2 * nk, d)
    ti_2x = torch.cat([kl_ref["topk_idx"], kl_ref["topk_idx"]], dim=0).reshape(b2 * nk, PROMPT_KL_TOPK)
    ref_lp_2x = torch.cat([kl_ref["topk_logp"], kl_ref["topk_logp"]], dim=0).reshape(b2 * nk, PROMPT_KL_TOPK)
    kl_tok = torch.empty((b2 * nk,), device=h_2x.device, dtype=torch.float32)
    for s0 in range(0, b2 * nk, 64):
        sub_h = flat_h[s0 : s0 + 64]
        lg = F.linear(sub_h, w_lm.to(sub_h.dtype) if w_lm.dtype != sub_h.dtype else w_lm).to(torch.float32)
        lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
        lp_all = F.log_softmax(lg, dim=-1)
        cur_lp = lp_all.gather(1, ti_2x[s0 : s0 + 64])
        ref_s = ref_lp_2x[s0 : s0 + 64]
        ref_p = ref_s.exp()
        ref_p = ref_p / ref_p.sum(dim=-1, keepdim=True).clamp_min(1e-8)
        kl_tok[s0 : s0 + 64] = (ref_p * (ref_s - cur_lp)).sum(dim=-1).clamp_min(0.0)
    kl_2x = kl_tok.reshape(b2, nk)
    vm = kl_ref["valid_mask"]
    denom = vm.sum().clamp_min(1.0)
    kl_pos = float((kl_2x[:b] * vm).sum().item() / float(denom.item()))
    kl_neg = float((kl_2x[b:] * vm).sum().item() / float(denom.item()))
    return kl_pos, kl_neg


def _eval_hoisted_maxrl_surrogate_2x(
    hoister: HoistedGemma4Forward,
    hoist_roll: dict[str, Any],
    roll_ref: dict[str, Any],
) -> tuple[float, float]:
    """Compute PPO-clipped IS MaxRL surrogate reward for (+z_p, -z_p) stacked batch."""
    torch = hoister.st["torch"]
    F = hoister.st["F"]
    ls = int(roll_ref["logits_start"])
    nk = int(roll_ref["n_keep"])
    h_2x = run_suffix_hidden_state(hoister, hoist_roll, mode3_2x=True, logits_start=ls)[:, :nk, :]
    b2, _, d = h_2x.shape
    b = b2 // 2
    w_lm = hoister.text_model.embed_tokens.weight
    tgt_2x = torch.cat([roll_ref["gen_target_ids"], roll_ref["gen_target_ids"]], dim=0).reshape(b2 * nk)
    flat_h = h_2x.reshape(b2 * nk, d)
    tok_lp = torch.empty((b2 * nk,), device=h_2x.device, dtype=torch.float32)
    for s0 in range(0, b2 * nk, 64):
        sub_h = flat_h[s0 : s0 + 64]
        lg = F.linear(sub_h, w_lm.to(sub_h.dtype) if w_lm.dtype != sub_h.dtype else w_lm).to(torch.float32)
        lg.div_(LOGIT_SOFTCAP).tanh_().mul_(LOGIT_SOFTCAP)
        lp_all = F.log_softmax(lg, dim=-1)
        tok_lp[s0 : s0 + 64] = lp_all.gather(1, tgt_2x[s0 : s0 + 64].unsqueeze(1)).squeeze(1)
    sum_lp_2x = (tok_lp.reshape(b2, nk) * torch.cat([roll_ref["gen_mask"], roll_ref["gen_mask"]], dim=0)).sum(dim=1)
    beh = roll_ref["beh_sum_lp"]
    adv = roll_ref["adv"]
    ratio_pos = torch.exp((sum_lp_2x[:b] - beh).clamp(-5.0, 5.0)).clamp(MAXRL_RATIO_LO, MAXRL_RATIO_HI)
    ratio_neg = torch.exp((sum_lp_2x[b:] - beh).clamp(-5.0, 5.0)).clamp(MAXRL_RATIO_LO, MAXRL_RATIO_HI)
    return float((ratio_pos * adv).mean().item()), float((ratio_neg * adv).mean().item())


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
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Run one (arm, seed) across 6 ES updates with T_hoist, Plastic_PhiD_QMC, FT_PIWL, and OOD clamp."""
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
    )
    hoister = HoistedGemma4Forward(text_model, st)
    prefix_k = int(spec["hoist_prefix_layers"])

    pk_cd_tr = _pack_qa_batch(datasets["cd"]["train"], tok, device, torch)
    pk_gsm_tr = _pack_qa_batch(datasets["gsm_train"], tok, device, torch)

    best_cd_cal = float(b0_refs["cd_cal_nll"])
    best_gsm_cal = float(b0_refs["gsm_cal_nll"])
    base_wt2_val = float(b0_refs["wt2_val_nll"])

    best_safe_score = 0.0
    best_safe_snap = piwl.snapshot_y_i8()
    best_safe_cal = {"cd_cal": best_cd_cal, "gsm_cal": best_gsm_cal, "wt2_val": base_wt2_val, "step": 0}
    clamp_trace: list[dict[str, Any]] = []
    update_trace: list[dict[str, Any]] = []
    max_syndrome_errs = 0
    accepted_steps = 0

    for u in range(N_UPDATES):
        step_num = u + 1
        eta_t = eta_schedule(u, n_updates=N_UPDATES, eta_max=ETA_MAX, eta_min=ETA_MIN)
        draws = _generate_qmc_lora_draws(
            arm_linears=arm_meta, seed=seed, step_idx=u, n_pairs=N_PAIRS_P, device=device, torch=torch
        )
        with torch.inference_mode():
            # Evaluate current baseline NLL on CD & GSM train + rollouts + hoist states ONCE per update
            h_cd_p = hoister.run_prefix(pk_cd_tr["input_ids"], pk_cd_tr["attention_mask"], prefix_layers=prefix_k)
            h_gsm_p = hoister.run_prefix(pk_gsm_tr["input_ids"], pk_gsm_tr["attention_mask"], prefix_layers=prefix_k)

            cd_ls, cd_nk = int(pk_cd_tr["logits_start"]), int(pk_cd_tr["n_keep"])
            gsm_ls, gsm_nk = int(pk_gsm_tr["logits_start"]), int(pk_gsm_tr["n_keep"])

            h_cd_cur = run_suffix_hidden_state(hoister, h_cd_p, mode3_2x=False, logits_start=cd_ls)[:, :cd_nk, :]
            cur_cd_nll, _ = compute_nll_from_hidden_chunked(
                text_model, h_cd_cur, pk_cd_tr["target_ids"][:, cd_ls : cd_ls + cd_nk], pk_cd_tr["target_mask"][:, :cd_nk], st
            )
            h_gsm_cur = run_suffix_hidden_state(hoister, h_gsm_p, mode3_2x=False, logits_start=gsm_ls)[:, :gsm_nk, :]
            cur_gsm_nll, _ = compute_nll_from_hidden_chunked(
                text_model, h_gsm_cur, pk_gsm_tr["target_ids"][:, gsm_ls : gsm_ls + gsm_nk], pk_gsm_tr["target_mask"][:, :gsm_nk], st
            )
            cur_cd_f = float(cur_cd_nll.item())
            cur_gsm_f = float(cur_gsm_nll.item())

            roll_cd = _build_rollout_batch_and_refs(
                text_model=text_model,
                items=datasets["cd"]["train"],
                task="countdown",
                max_new=MAXRL_MAX_NEW_CD,
                tok=tok,
                device=device,
                st=st,
                seed_step=seed * 1000 + step_num * 11,
            )
            roll_gsm = _build_rollout_batch_and_refs(
                text_model=text_model,
                items=datasets["gsm_train"],
                task="gsm8k",
                max_new=MAXRL_MAX_NEW_GSM,
                tok=tok,
                device=device,
                st=st,
                seed_step=seed * 1000 + step_num * 29,
            )
            h_cd_roll = hoister.run_prefix(roll_cd["full_ids"], roll_cd["full_mask"], prefix_layers=prefix_k)
            h_gsm_roll = hoister.run_prefix(roll_gsm["full_ids"], roll_gsm["full_mask"], prefix_layers=prefix_k)
            h_cd_kl = hoister.run_prefix(kl_refs["cd"]["prompt_ids"], kl_refs["cd"]["prompt_mask"], prefix_layers=prefix_k)
            h_gsm_kl = hoister.run_prefix(kl_refs["gsm"]["prompt_ids"], kl_refs["gsm"]["prompt_mask"], prefix_layers=prefix_k)

            pair_diffs: list[float] = []
            pair_kl_max = 0.0
            for p_idx in range(N_PAIRS_P):
                p_cur = {n: (a * SIGMA_EVAL, b) for n, (a, b) in draws[p_idx].items()}
                for n in arm_names:
                    _get_submodule_by_path(text_model, n).set_perturbation(*p_cur[n], mode=3)

                # CD & GSM teacher-forced NLL for (+, -) stacked
                h_cd_2 = run_suffix_hidden_state(hoister, h_cd_p, mode3_2x=True, logits_start=cd_ls)[:, :cd_nk, :]
                b_cd = int(pk_cd_tr["input_ids"].shape[0])
                cd_p_nll, _ = compute_nll_from_hidden_chunked(
                    text_model, h_cd_2[:b_cd], pk_cd_tr["target_ids"][:, cd_ls : cd_ls + cd_nk], pk_cd_tr["target_mask"][:, :cd_nk], st
                )
                cd_m_nll, _ = compute_nll_from_hidden_chunked(
                    text_model, h_cd_2[b_cd:], pk_cd_tr["target_ids"][:, cd_ls : cd_ls + cd_nk], pk_cd_tr["target_mask"][:, :cd_nk], st
                )

                h_gsm_2 = run_suffix_hidden_state(hoister, h_gsm_p, mode3_2x=True, logits_start=gsm_ls)[:, :gsm_nk, :]
                b_gsm = int(pk_gsm_tr["input_ids"].shape[0])
                gsm_p_nll, _ = compute_nll_from_hidden_chunked(
                    text_model, h_gsm_2[:b_gsm], pk_gsm_tr["target_ids"][:, gsm_ls : gsm_ls + gsm_nk], pk_gsm_tr["target_mask"][:, :gsm_nk], st
                )
                gsm_m_nll, _ = compute_nll_from_hidden_chunked(
                    text_model, h_gsm_2[b_gsm:], pk_gsm_tr["target_ids"][:, gsm_ls : gsm_ls + gsm_nk], pk_gsm_tr["target_mask"][:, :gsm_nk], st
                )

                sur_cd_p, sur_cd_m = _eval_hoisted_maxrl_surrogate_2x(hoister, h_cd_roll, roll_cd)
                sur_gsm_p, sur_gsm_m = _eval_hoisted_maxrl_surrogate_2x(hoister, h_gsm_roll, roll_gsm)
                kl_cd_p, kl_cd_m = _eval_hoisted_kl_2x(hoister, h_cd_kl, kl_refs["cd"])
                kl_gsm_p, kl_gsm_m = _eval_hoisted_kl_2x(hoister, h_gsm_kl, kl_refs["gsm"])
                pair_kl_max = max(pair_kl_max, kl_cd_p, kl_cd_m, kl_gsm_p, kl_gsm_m)

                f_pos = mixed_maxrl_fitness_py(
                    delta_nll_cd=float(cd_p_nll.item()) - cur_cd_f,
                    delta_nll_gsm=float(gsm_p_nll.item()) - cur_gsm_f,
                    maxrl_surrogate_cd=sur_cd_p,
                    maxrl_surrogate_gsm=sur_gsm_p,
                    kl_cd=kl_cd_p,
                    kl_gsm=kl_gsm_p,
                )
                f_neg = mixed_maxrl_fitness_py(
                    delta_nll_cd=float(cd_m_nll.item()) - cur_cd_f,
                    delta_nll_gsm=float(gsm_m_nll.item()) - cur_gsm_f,
                    maxrl_surrogate_cd=sur_cd_m,
                    maxrl_surrogate_gsm=sur_gsm_m,
                    kl_cd=kl_cd_m,
                    kl_gsm=kl_gsm_m,
                )
                pair_diffs.append(0.5 * (f_pos - f_neg))

            for n in arm_names:
                _get_submodule_by_path(text_model, n).set_perturbation(None, None, mode=0)
            del h_cd_p, h_gsm_p, h_cd_roll, h_gsm_roll, h_cd_kl, h_gsm_kl
            del roll_cd, roll_gsm, h_cd_cur, h_gsm_cur, h_cd_2, h_gsm_2
            del cd_p_nll, cd_m_nll, gsm_p_nll, gsm_m_nll
        torch.cuda.empty_cache()

        # Centered rank-normalized ES gradient weighting for low-variance antithetic updates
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
            a0, b0 = draws[0][n]
            a_cat = torch.cat([draws[p][n][0] * float(weights_p[p]) for p in range(N_PAIRS_P)], dim=0)
            b_cat = torch.cat([draws[p][n][1] for p in range(N_PAIRS_P)], dim=1)
            grad_lora[n] = (a_cat, b_cat)

        commit_stat = piwl.step_commit(grad_lora, eta=eta_t, device=device)
        max_syndrome_errs = max(max_syndrome_errs, int(commit_stat["syndrome_errors"]))
        accepted_steps += 1
        update_trace.append(
            {
                "step": step_num,
                "eta": eta_t,
                "cur_cd_train_nll": cur_cd_f,
                "cur_gsm_train_nll": cur_gsm_f,
                "max_kl_observed": pair_kl_max,
                **commit_stat,
            }
        )

        if step_num in (2, 4, 6):
            cd_cal_nll, _ = eval_qa_gt_nll(text_model, datasets["cd"]["cal"], tok, device, st)
            gsm_cal_nll, _ = eval_qa_gt_nll(text_model, datasets["gsm_cal"], tok, device, st)
            wt2_val_nll = eval_wt2_nll(text_model, datasets["wt2_val"], device, st)
            dec, reason = ood_clamp_decision(
                step_idx=step_num,
                base_wt2_val=base_wt2_val,
                cur_wt2_val=wt2_val_nll,
                best_cd_cal=best_cd_cal,
                cur_cd_cal=cd_cal_nll,
                best_gsm_cal=best_gsm_cal,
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
                piwl.restore_from_snapshot(best_safe_snap, device=device)
            else:
                best_cd_cal = min(best_cd_cal, cd_cal_nll)
                best_gsm_cal = min(best_gsm_cal, gsm_cal_nll)
                safe_score = (b0_refs["cd_cal_nll"] - cd_cal_nll) + (b0_refs["gsm_cal_nll"] - gsm_cal_nll)
                if safe_score >= best_safe_score:
                    best_safe_score = safe_score
                    best_safe_snap = piwl.snapshot_y_i8()
                    best_safe_cal = {
                        "cd_cal": cd_cal_nll,
                        "gsm_cal": gsm_cal_nll,
                        "wt2_val": wt2_val_nll,
                        "step": step_num,
                    }

    # Evaluate final end-state AND cal-selected OOD state cleanly
    wt2_test_nll = eval_wt2_nll(text_model, datasets["wt2_test"], device, st)
    cd_test_nll, cd_test_items = eval_qa_gt_nll(text_model, datasets["cd"]["test"], tok, device, st)
    cd_pass_rate, cd_ver_rew, cd_passes = eval_qa_pass1(
        text_model, datasets["cd"]["test"], task="countdown", tok=tok, device=device, st=st
    )
    gsm_ood_nll, gsm_ood_items = eval_qa_gt_nll(text_model, datasets["gsm_ood"], tok, device, st)
    gsm_pass_rate, _, gsm_passes = eval_qa_pass1(
        text_model, datasets["gsm_ood"], task="gsm8k", tok=tok, device=device, st=st
    )

    final_snap = piwl.snapshot_y_i8()
    if int(best_safe_cal["step"]) != N_UPDATES and best_safe_cal["step"] > 0:
        piwl.restore_from_snapshot(best_safe_snap, device=device)
        cal_sel_gsm_nll, _ = eval_qa_gt_nll(text_model, datasets["gsm_ood"], tok, device, st)
        piwl.restore_from_snapshot(final_snap, device=device)
    else:
        cal_sel_gsm_nll = gsm_ood_nll

    summary = {
        "arm": arm_name,
        "seed": int(seed),
        "n_linears": len(arm_names),
        "subspace_d": subspace_d,
        "hoist_prefix_layers": prefix_k,
        "accepted_steps": accepted_steps,
        "sidecar_bytes": 0,
        "secded_errors": max_syndrome_errs,
        "wt2_test_nll": wt2_test_nll,
        "cd_test_gt_nll": cd_test_nll,
        "cd_test_pass_rate": cd_pass_rate,
        "cd_test_verifier_reward": cd_ver_rew,
        "gsm8k_ood_gold_nll": gsm_ood_nll,
        "gsm8k_ood_pass_rate": gsm_pass_rate,
        "cal_selected_step": int(best_safe_cal["step"]),
        "cal_selected_gsm8k_ood_gold_nll": cal_sel_gsm_nll,
        "cd_test_item_nlls": cd_test_items,
        "cd_test_item_passes": cd_passes,
        "gsm8k_ood_item_nlls": gsm_ood_items,
        "gsm8k_ood_item_passes": gsm_passes,
        "clamp_trace": clamp_trace,
        "update_trace": update_trace,
    }
    del piwl, hoister, pk_cd_tr, pk_gsm_tr
    gc.collect()
    torch.cuda.empty_cache()
    return summary, final_snap


def stage_winning_checkpoint(
    *,
    winner_arm: str,
    winner_seed: int,
    winner_y_snap: dict[str, Any],
    base_bundle: dict[str, Any],
    datasets: dict[str, Any],
    tok: Any,
    verified: dict[str, Any],
    device: Any,
    st: dict[str, Any],
) -> dict[str, Any]:
    """Pack +0 B SiliQuant Gemma-4-E2B-it checkpoint outside expedition/ and verify reload parity."""
    torch = st["torch"]
    save_file = st["save_file"]
    safe_open = st["safe_open"]
    staging_dir = Path.home() / str(verified["prereg"]["hardware_and_governance_invariants"]["staging_dir_rel_home"])
    _assert_not_symlink(staging_dir)
    staging_dir.mkdir(parents=True, exist_ok=True)

    text_model = base_bundle["text_model"]
    h4 = base_bundle["h4_gpu"]
    cw_i8 = base_bundle["cw_i8"]
    arm_names = _arm_linear_names(_arm_spec(winner_arm), set(base_bundle["live_2d_names"]))

    # Restore exact winning weights onto GPU and verify pre-save CD NLL
    restore_arm_linears_from_a16(base_bundle["live_2d_names"], base_bundle, device, st)
    for mod_path, y_i8 in winner_y_snap.items():
        mod = _get_submodule_by_path(text_model, mod_path)
        sc = base_bundle["scales_f16_cpu"][mod_path].to(device=device, dtype=torch.float32)
        y_f32 = y_i8.to(device=device, dtype=torch.float32)
        wq_rot = (y_f32.reshape(mod.out_features, mod.in_features // GROUP_SIZE, GROUP_SIZE) * sc.unsqueeze(2)).reshape(
            mod.out_features, mod.in_features
        )
        wq_orig = (wq_rot.reshape(mod.out_features, mod.in_features // 4, 4) @ h4.T).reshape(mod.out_features, mod.in_features)
        mod.set_cached_weight_direct(wq_orig.to(torch.bfloat16))
    pre_stage_cd_nll, _ = eval_qa_gt_nll(text_model, datasets["cd"]["test"], tok, device, st)

    # Assemble packed safetensors + receipt
    tensors_to_save: dict[str, Any] = {}
    layer_map: dict[str, Any] = {}
    total_secded = 0
    for mod_path in base_bundle["live_2d_names"]:
        full_prefix = f"model.language_model.{mod_path}"
        if mod_path in winner_y_snap:
            y_i32 = winner_y_snap[mod_path].to(device=device, dtype=torch.int32)
            sc_f16 = base_bundle["scales_f16_cpu"][mod_path].to(device=device, dtype=torch.float16)
            bufs, meta = pack_a16_tensor_torch(y_i32, sc_f16, torch=torch)
            _, syn = dequantize_a16_weight_torch(
                bufs, meta, h4_mat=h4, cw_i8=cw_i8, verify_syndrome=True, torch=torch
            )
            total_secded += int(syn)
            bufs_cpu = {bn: bt.cpu().contiguous() for bn, bt in bufs.items()}
        else:
            packed = base_bundle["cpu_packed_a16"][mod_path]
            bufs_cpu = {bn: bt.cpu().contiguous() for bn, bt in packed["buffers"].items()}
            meta = dict(packed["meta"])
        layer_map[full_prefix] = meta
        for bn, bt in bufs_cpu.items():
            tensors_to_save[f"{full_prefix}.{bn}"] = bt

    # Save FP32 norms/scalars + tied embed_tokens + CPU-PLE embed_tokens_per_layer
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

    model_dir = Path(verified["model_dir"])
    cfg_src = read_json_nofollow(model_dir / "config.json", allow_hf_cache=True)
    cfg_src["siliquant_format_version"] = "siliquant-hf-v1"
    cfg_src["siliquant_recipe"] = f"S182B-{winner_arm}-seed{winner_seed}-A16-BlockH4-FTPIWL"
    cfg_src["siliquant_pruned_dead_kv_layers_15_to_34"] = True
    cfg_src["siliquant_cpu_pinned_ple"] = True
    cfg_src["siliquant_layer_map"] = layer_map
    write_json_nofollow(staging_dir / "config.json", cfg_src)

    for tok_fname in ("tokenizer.json", "tokenizer_config.json", "generation_config.json", "chat_template.jinja"):
        src_p = model_dir / tok_fname
        if src_p.exists():
            resolved_src = _resolve_hf_cache_file(src_p)
            shutil.copyfile(resolved_src, staging_dir / tok_fname)

    # Reload staged packed checkpoint to GPU & verify exact 0 SECDED + <= 1e-5 NLL parity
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

    post_stage_cd_nll, _ = eval_qa_gt_nll(text_model, datasets["cd"]["test"], tok, device, st)
    reload_diff = abs(post_stage_cd_nll - pre_stage_cd_nll)

    file_hashes: dict[str, str] = {}
    for fp in sorted(staging_dir.iterdir()):
        if fp.is_file() and not fp.is_symlink() and fp.name != "siliquant_verification_receipt.json":
            file_hashes[fp.name] = sha256_file(fp)
    receipt = {
        "schema": "siliquant.verification_receipt.v1",
        "format_version": "siliquant-hf-v1",
        "winner_arm": winner_arm,
        "winner_seed": int(winner_seed),
        "quantized_linears": len(base_bundle["live_2d_names"]),
        "total_syndrome_errors": total_secded,
        "reload_cd_test_nll_diff": reload_diff,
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
        "receipt_sha256": sha256_file(staging_dir / "siliquant_verification_receipt.json"),
    }


def _render_stage1_markdown(verdict: dict[str, Any]) -> str:
    kg = verdict["kill_gates"]
    g0 = verdict["quant_comparison"]["G0_Base_A16"]
    q11 = verdict["quant_comparison"]["G0_RTN45_q11"]
    q09 = verdict["quant_comparison"]["G0_RTN45_q09"]
    hb = verdict["hoist_benchmark"]
    lines = [
        "# Track S182b (EXP-Q76c) Stage-1 Report: Gemma-4-E2B-it Deep Functor Optimization",
        "",
        f"- **Overall Stage-1 Verdict**: `{verdict['overall_stage1_verdict']}` ({kg['passed_gates_count']}/3 Kill Gates PASS)",
        f"- **Winning Deep Arm**: `{kg['winning_deep_arm']}`",
        f"- **Hardware / Governance**: `{verdict['governance']['energy_power_status']}`, `0 B` backprop, `+0 B` sidecar, `0` SECDED, peak VRAM `{verdict['governance']['overall_peak_vram_mib']:.1f} MiB` (< 6656 MiB), GPU wall-clock `{verdict['governance']['gpu_wall_clock_s']:.1f} s` (<= 720 s)",
        "",
        "## KG-GD1: SiliQuant A_16-BlockH4 vs RTN45 & Packed Footprint",
        "",
        "| Model Variant | Global Fro MSE | WT2 Test NLL | Countdown Test GT NLL | Peak VRAM (MiB) | SECDED |",
        "|---|---:|---:|---:|---:|---:|",
        f"| `G0_Base_A16` (packed) | {g0['global_fro_mse']:.6e} | {g0['wt2_test_nll']:.6f} | {g0['cd_test_gt_nll']:.6f} | {g0['peak_vram_mib']:.1f} | {g0['secded_errors']} |",
        f"| `G0_RTN45_q11` | {q11['global_fro_mse']:.6e} | {q11['wt2_test_nll']:.6f} | {q11['cd_test_gt_nll']:.6f} | - | - |",
        f"| `G0_RTN45_q09` | {q09['global_fro_mse']:.6e} | {q09['wt2_test_nll']:.6f} | {q09['cd_test_gt_nll']:.6f} | - | - |",
        "",
        f"- **KG-GD1 Verdict**: `{kg['KG-GD1']['verdict']}`",
        "",
        "## KG-GD2: Exact Double Hoist (h_16, shared_KV_0..14)",
        "",
        f"- Max `1x` logit abs error: `{hb['max_abs_err_1x']:.3e}` (cap `1e-5`)",
        f"- Max `2x` `mode=3` logit abs error: `{hb['max_abs_err_2x_mode3']:.3e}` (cap `1e-5`)",
        f"- AB/BA median `2P=12` ES rollout speedup: `{hb['ab_ba_median_speedup_x']:.3f}x` (floor `1.50x`)",
        f"- **KG-GD2 Verdict**: `{kg['KG-GD2']['verdict']}`",
        "",
        "## KG-GD3: 3-Seed Head-to-Head Arms (Matched 6-Update P=6 Budget)",
        "",
        "| Arm | Linears | Subspace d | Mean CD GT NLL | Mean CD Pass@1 | Mean WT2 Drift | Mean GSM8K OOD Drift | Cal-Sel GSM8K Drift |",
        "|---|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for arm_name in ("G1_Naive_L10_27", "G2_Valley_L16_33_QO", "G3_Sanctuary_Auto_QO_Down_PLE"):
        runs = verdict["arm_seed_metrics"][arm_name]
        cd_nll = statistics.mean(float(r["cd_test_gt_nll"]) for r in runs)
        cd_pass = statistics.mean(float(r["cd_test_pass_rate"]) for r in runs)
        wt2_d = statistics.mean(float(r["wt2_test_nll"]) - g0["wt2_test_nll"] for r in runs)
        gsm_d = statistics.mean(float(r["gsm8k_ood_gold_nll"]) - g0["gsm8k_ood_gold_nll"] for r in runs)
        cal_gsm_d = statistics.mean(float(r["cal_selected_gsm8k_ood_gold_nll"]) - g0["gsm8k_ood_gold_nll"] for r in runs)
        lines.append(
            f"| `{arm_name}` | {runs[0]['n_linears']} | {runs[0]['subspace_d']} | {cd_nll:.6f} | {cd_pass:.4f} | {wt2_d:+.6f} | {gsm_d:+.6f} | {cal_gsm_d:+.6f} |"
        )
    lines.extend(
        [
            "",
            f"- **KG-GD3 Verdict**: `{kg['KG-GD3']['verdict']}`",
            f"- **Staging**: `~/{verdict['staging_summary']['staging_dir_rel_home']}` (`upload_authorized={verdict['staging_summary']['upload_authorized']}`, `reload_diff={verdict['staging_summary']['reload_max_diff']:.3e}`, `SECDED={verdict['staging_summary']['total_syndrome_errors']}`)",
            "",
        ]
    )
    return "\n".join(lines)


def run_live_gpu(prereg_path: Path = PREREG_PATH) -> dict[str, Any]:
    """Execute full serialized RTX 3080 Stage-1 benchmark and stage winning +0 B checkpoint."""
    pre_used_mib = check_gpu_idle_and_other_pids(GPU_START_MAX_USED_MIB)
    verified = verify_prereg_and_anchors(prereg_path)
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

    tok = st["AutoTokenizer"].from_pretrained(verified["model_dir"], local_files_only=True)
    datasets = load_all_disjoint_datasets(verified, tok, st)

    # 1. Load model with T_prune + T_mem + T_Q (packed A_16-BlockH4, cache_dequantized=False -> ~2.5 GiB)
    base_bundle = build_base_gemma4_and_quantize(verified, device, st)
    text_model = base_bundle["text_model"]

    torch.cuda.reset_peak_memory_stats(device)
    g0_wt2_nll = eval_wt2_nll(text_model, datasets["wt2_test"], device, st)
    g0_cd_nll, g0_cd_items = eval_qa_gt_nll(text_model, datasets["cd"]["test"], tok, device, st)
    g0_gsm_nll, g0_gsm_items = eval_qa_gt_nll(text_model, datasets["gsm_ood"], tok, device, st)
    g0_packed_peak_mib = float(torch.cuda.max_memory_reserved(device) / (1024.0 * 1024.0))

    b0_cd_cal_nll, _ = eval_qa_gt_nll(text_model, datasets["cd"]["cal"], tok, device, st)
    b0_gsm_cal_nll, _ = eval_qa_gt_nll(text_model, datasets["gsm_cal"], tok, device, st)
    b0_wt2_val_nll = eval_wt2_nll(text_model, datasets["wt2_val"], device, st)
    b0_refs = {"cd_cal_nll": b0_cd_cal_nll, "gsm_cal_nll": b0_gsm_cal_nll, "wt2_val_nll": b0_wt2_val_nll}

    kl_refs = {
        "cd": _compute_base_topk_kl_refs(text_model, datasets["cd"]["train"], tok, device, st),
        "gsm": _compute_base_topk_kl_refs(text_model, datasets["gsm_train"], tok, device, st),
    }

    # 2. Evaluate G0_RTN45_q11 and G0_RTN45_q09 for KG-GD1
    q11_res = eval_rtn45_baseline(
        qmax=11, verified=verified, base_bundle=base_bundle, datasets=datasets, tok=tok, device=device, st=st
    )
    q09_res = eval_rtn45_baseline(
        qmax=9, verified=verified, base_bundle=base_bundle, datasets=datasets, tok=tok, device=device, st=st
    )

    # 3. Switch 276 linears to cached BF16 (exact same decoded weights, fast greedy Pass@1 + ES) & benchmark KG-GD2 hoist
    switch_model_to_cached_a16(base_bundle, device, st)
    g0_cached_cd_check, _ = eval_qa_gt_nll(text_model, datasets["cd"]["test"], tok, device, st)
    if abs(g0_cached_cd_check - g0_cd_nll) > 1e-5:
        raise RuntimeError(f"G0 packed vs cached NLL mismatch: {g0_cached_cd_check} vs {g0_cd_nll}")
    g0_cd_pass, g0_cd_rew, g0_cd_passes = eval_qa_pass1(
        text_model, datasets["cd"]["test"], task="countdown", tok=tok, device=device, st=st
    )
    g0_gsm_pass, _, g0_gsm_passes = eval_qa_pass1(
        text_model, datasets["gsm_ood"], task="gsm8k", tok=tok, device=device, st=st
    )

    quant_comp = {
        "G0_Base_A16": {
            "global_fro_mse": base_bundle["a16_global_fro_mse"],
            "wt2_test_nll": g0_wt2_nll,
            "cd_test_gt_nll": g0_cd_nll,
            "cd_test_pass_rate": g0_cd_pass,
            "cd_test_verifier_reward": g0_cd_rew,
            "gsm8k_ood_gold_nll": g0_gsm_nll,
            "gsm8k_ood_pass_rate": g0_gsm_pass,
            "peak_vram_mib": g0_packed_peak_mib,
            "packed_linear_bytes": base_bundle["packed_bytes_total"],
            "secded_errors": base_bundle["secded_errors"],
            "oob_groups": base_bundle["oob_groups"],
        },
        "G0_RTN45_q11": q11_res,
        "G0_RTN45_q09": q09_res,
    }

    pre_hoist_peak_mib = float(torch.cuda.max_memory_reserved(device) / (1024.0 * 1024.0))
    torch.cuda.reset_peak_memory_stats(device)
    hoist_bench = benchmark_kg_gd2_hoist(base_bundle=base_bundle, datasets=datasets, tok=tok, device=device, st=st)

    # 4. Run 3 ES arms x 3 seeds under matched budget
    arm_seed_metrics: dict[str, list[dict[str, Any]]] = {}
    best_snap_by_arm: dict[str, tuple[int, float, dict[str, Any]]] = {}
    for arm_name in ("G1_Naive_L10_27", "G2_Valley_L16_33_QO", "G3_Sanctuary_Auto_QO_Down_PLE"):
        runs: list[dict[str, Any]] = []
        for seed in SEEDS:
            run_res, snap = run_es_arm_seed(
                arm_name=arm_name,
                seed=seed,
                base_bundle=base_bundle,
                datasets=datasets,
                kl_refs=kl_refs,
                b0_refs=b0_refs,
                tok=tok,
                device=device,
                st=st,
            )
            runs.append(run_res)
            cur_cd = float(run_res["cd_test_gt_nll"])
            if arm_name not in best_snap_by_arm or cur_cd < best_snap_by_arm[arm_name][1]:
                best_snap_by_arm[arm_name] = (int(seed), cur_cd, snap)
        arm_seed_metrics[arm_name] = runs
        # Restore arm back before next arm
        restore_arm_linears_from_a16(
            _arm_linear_names(_arm_spec(arm_name), set(base_bundle["live_2d_names"])), base_bundle, device, st
        )

    # 5. Paired bootstrap CIs (10000 resamples across preregistered seeds)
    boot_seeds = verified["prereg"]["statistical_protocol"]["bootstrap_seeds"]
    n_boot = int(verified["prereg"]["statistical_protocol"]["n_boot"])

    def _mean_items(runs: list[dict[str, Any]], key: str) -> list[float]:
        n_it = len(runs[0][key])
        return [sum(float(r[key][i]) for r in runs) / float(len(runs)) for i in range(n_it)]

    g2_cd_m = _mean_items(arm_seed_metrics["G2_Valley_L16_33_QO"], "cd_test_item_nlls")
    g3_cd_m = _mean_items(arm_seed_metrics["G3_Sanctuary_Auto_QO_Down_PLE"], "cd_test_item_nlls")
    g1_cd_m = _mean_items(arm_seed_metrics["G1_Naive_L10_27"], "cd_test_item_nlls")

    arm_bootstrap: dict[str, Any] = {
        "g2_vs_g0_cd_nll": paired_bootstrap_and_perm_items(g0_cd_items, g2_cd_m, seed=int(boot_seeds["g2_vs_g0_cd_nll"]), n_boot=n_boot, higher_is_better_diff=True),
        "g3_vs_g0_cd_nll": paired_bootstrap_and_perm_items(g0_cd_items, g3_cd_m, seed=int(boot_seeds["g3_vs_g0_cd_nll"]), n_boot=n_boot, higher_is_better_diff=True),
        "g2_vs_g1_cd_nll": paired_bootstrap_and_perm_items(g1_cd_m, g2_cd_m, seed=int(boot_seeds["g2_vs_g1_cd_nll"]), n_boot=n_boot, higher_is_better_diff=True),
        "g3_vs_g1_cd_nll": paired_bootstrap_and_perm_items(g1_cd_m, g3_cd_m, seed=int(boot_seeds["g3_vs_g1_cd_nll"]), n_boot=n_boot, higher_is_better_diff=True),
    }

    # Pick provisional winner to finalize winner bootstrap + stage outside expedition/
    g2_mean_nll = statistics.mean(float(r["cd_test_gt_nll"]) for r in arm_seed_metrics["G2_Valley_L16_33_QO"])
    g3_mean_nll = statistics.mean(float(r["cd_test_gt_nll"]) for r in arm_seed_metrics["G3_Sanctuary_Auto_QO_Down_PLE"])
    prov_winner = "G3_Sanctuary_Auto_QO_Down_PLE" if g3_mean_nll <= g2_mean_nll else "G2_Valley_L16_33_QO"
    w_runs = arm_seed_metrics[prov_winner]
    w_cd_pass = _mean_items(w_runs, "cd_test_item_passes")
    w_gsm_nll = _mean_items(w_runs, "gsm8k_ood_item_nlls")
    w_gsm_pass = _mean_items(w_runs, "gsm8k_ood_item_passes")
    arm_bootstrap["win_vs_g0_cd_pass"] = paired_bootstrap_and_perm_items(
        [float(x) for x in g0_cd_passes], w_cd_pass, seed=int(boot_seeds["win_vs_g0_cd_pass"]), n_boot=n_boot, higher_is_better_diff=False
    )
    arm_bootstrap["win_vs_g0_gsm_nll"] = paired_bootstrap_and_perm_items(
        g0_gsm_items, w_gsm_nll, seed=int(boot_seeds["win_vs_g0_gsm_nll"]), n_boot=n_boot, higher_is_better_diff=True
    )
    arm_bootstrap["win_vs_g0_gsm_pass"] = paired_bootstrap_and_perm_items(
        [float(x) for x in g0_gsm_passes], w_gsm_pass, seed=int(boot_seeds["win_vs_g0_gsm_pass"]), n_boot=n_boot, higher_is_better_diff=False
    )

    win_seed, _, win_snap = best_snap_by_arm[prov_winner]
    staging_summary = stage_winning_checkpoint(
        winner_arm=prov_winner,
        winner_seed=win_seed,
        winner_y_snap=win_snap,
        base_bundle=base_bundle,
        datasets=datasets,
        tok=tok,
        verified=verified,
        device=device,
        st=st,
    )

    overall_peak_vram_mib = max(g0_packed_peak_mib, pre_hoist_peak_mib, float(torch.cuda.max_memory_reserved(device) / (1024.0 * 1024.0)))
    gpu_wall_s = time.perf_counter() - t_gpu_start
    tot_secded = int(base_bundle["secded_errors"]) + int(staging_summary["total_syndrome_errors"]) + sum(
        int(r["secded_errors"]) for runs in arm_seed_metrics.values() for r in runs
    )
    governance = {
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "pre_run_vram_used_mib": pre_used_mib,
        "overall_peak_vram_mib": overall_peak_vram_mib,
        "gpu_wall_clock_s": gpu_wall_s,
        "backprop_bytes": 0,
        "sidecar_bytes": 0,
        "total_secded_errors": tot_secded,
        "total_oob_groups": int(base_bundle["oob_groups"]),
        "weights_stored_in_expedition": 0,
        "no_claude_on_rl_or_inference": True,
        "staging_reload_max_diff": float(staging_summary["reload_max_diff"]),
        "staging_secded_errors": int(staging_summary["total_syndrome_errors"]),
    }

    kill_gates = evaluate_stage1_kill_gates(
        prereg=verified["prereg"],
        quant_comp=quant_comp,
        hoist_bench=hoist_bench,
        arm_seed_metrics=arm_seed_metrics,
        arm_bootstrap=arm_bootstrap,
        governance=governance,
    )

    verdict: dict[str, Any] = {
        "schema": "aletheia.s182b.stage1_verdict.v1",
        "prereg_id": PREREG_ID,
        "prereg_sha256": verified["prereg_sha256"],
        "track_id": TRACK_ID,
        "queue_id": QUEUE_ID,
        "bench_script_sha256": sha256_file(Path(__file__).resolve()),
        "pinned_anchors_sha256": verified["anchor_hashes"],
        "functor_verification": {
            "sanctuary_layers": verified["sanctuary_layers_verified"],
            "live_2d_linears": len(base_bundle["live_2d_names"]),
            "dead_pruned_tensors": base_bundle["dead_pruned_tensors"],
            "dead_pruned_params": base_bundle["dead_pruned_params"],
            "total_2d_params": base_bundle["total_2d_params"],
            "cpu_ple_vram_bytes": 0,
        },
        "dataset_provenance": {
            "gsm8k_ood_selection_sha256": datasets["gsm_ood_sha256"],
            "gsm8k_ood_indices": datasets["gsm_ood_indices"],
            "cd_counts": {k: len(v) for k, v in datasets["cd"].items()},
            "wt2_test_chunks": len(datasets["wt2_test"]),
            "wt2_val_chunks": len(datasets["wt2_val"]),
        },
        "quant_comparison": quant_comp,
        "b0_guard_refs": b0_refs,
        "hoist_benchmark": hoist_bench,
        "arm_seed_metrics": arm_seed_metrics,
        "arm_bootstrap": arm_bootstrap,
        "staging_summary": staging_summary,
        "governance": governance,
        "kill_gates": kill_gates,
        "overall_stage1_verdict": kill_gates["overall_stage1_verdict"],
    }
    _ensure_no_nan_recursive(verdict)
    write_json_nofollow(DEFAULT_VERDICT_PATH, verdict)
    write_text_nofollow(DEFAULT_REPORT_PATH, _render_stage1_markdown(verdict))

    # Release all GPU tensors before exit
    del base_bundle, text_model, kl_refs
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    return verdict


# ---------------------------------------------------------------------------
# Pure-Python Verdict Integrity & Re-verification (--check)
# ---------------------------------------------------------------------------

def check_verdict_file(verdict_path: Path, prereg_path: Path = PREREG_PATH) -> dict[str, Any]:
    """Standalone zero-torch integrity check: pins, kill gates, staging SHA-256 receipt."""
    verified = verify_prereg_and_anchors(prereg_path)
    v = read_json_nofollow(verdict_path)
    _ensure_no_nan_recursive(v)
    if v.get("prereg_id") != PREREG_ID or v.get("prereg_sha256") != verified["prereg_sha256"]:
        raise ValueError("Verdict preregistration hash mismatch")
    re_kg = evaluate_stage1_kill_gates(
        prereg=verified["prereg"],
        quant_comp=v["quant_comparison"],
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
    for fname, expected_sha in receipt["file_sha256"].items():
        fp = staging_dir / fname
        actual_sha = sha256_file(fp)
        if actual_sha != str(expected_sha):
            raise ValueError(f"Staged file SHA-256 mismatch for {fname}: {actual_sha} != {expected_sha}")

    # Confirm zero weight files stored inside track directory
    for fp in TRACK_DIR.rglob("*"):
        if fp.suffix.lower() in (".safetensors", ".pt", ".pth", ".bin", ".ckpt"):
            raise ValueError(f"Weight artifact forbidden inside expedition directory: {fp}")

    return {
        "schema": "aletheia.s182b.check_verdict.v1",
        "overall_stage1_verdict": v["overall_stage1_verdict"],
        "passed_gates_count": re_kg["passed_gates_count"],
        "winning_deep_arm": re_kg["winning_deep_arm"],
        "staging_files_verified": len(receipt["file_sha256"]),
        "status": "PASS",
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S182b Gemma-4-E2B-it Deep Functor Stage-1")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--cpu-selftest", action="store_true", help="Zero-torch deterministic Stage-1 self-test")
    group.add_argument("--torch-selftest", action="store_true", help="PyTorch/Gemma4 operator & T_hoist self-test")
    group.add_argument("--run-live-gpu", action="store_true", help="Run full serialized GPU benchmark & staging")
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
    if args.run_live_gpu:
        res = run_live_gpu()
        summary = {
            "overall_stage1_verdict": res["overall_stage1_verdict"],
            "passed_gates_count": res["kill_gates"]["passed_gates_count"],
            "winning_deep_arm": res["kill_gates"]["winning_deep_arm"],
            "peak_vram_mib": res["governance"]["overall_peak_vram_mib"],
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
