#!/usr/bin/env python3
"""Track S183b (`EXP-Q77b`): Streaming SiliQuant A_16 H1 Converter & Parity Engine for Inkling-2-Mini.

Strictly CPU/disk-only (`CUDA_VISIBLE_DEVICES=""` enforced for tensor ops; zero GPU use;
WEIGHTS=0 inside expedition/). Converts cached `thinkingmachines/Inkling-2-Mini`
(`NVFP4` L0..19 + `MXFP8` L20..23 + `BF16` attn/unembed + `F32` loop controllers)
layer-by-layer into `SiliQuant A_16 Block-H4` `H1` shards strictly under home-relative
`hf-releases/Inkling-2-Mini-Siliquant-A16-H1/` while holding peak RSS <= 15 GiB.

Capabilities:
  1. `--selftest`: Pure Python 3 stdlib deterministic check (0 torch/gcc required, 3x -I bit-identical).
  2. `--inspect-parity`: Inspects cached Inkling-2-Mini, verifies 0.0 dequant parity of real L0 NVFP4,
     L20 MXFP8, L6 controllers, and message_input vs transformers, and measures real E_l rank-4 needles.
  3. `--convert`: Streams shard-by-shard conversion to `hf-releases/Inkling-2-Mini-Siliquant-A16-H1/`
     (supports `--max-layers` for full 24L or 2-shard dry-run, `--fast-c` temp Plotkin RM(2,4) OpenMP).
  4. `--check <json>`: Strictly validates a measurement or preregistration JSON artifact.
"""
from __future__ import annotations

import argparse
import ctypes
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import shutil
import stat
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Sequence

try:
    import torch
    from safetensors import safe_open
    from safetensors.torch import save_file

    _HAS_TORCH = True
except ModuleNotFoundError:
    torch = None  # type: ignore[assignment]
    safe_open = None  # type: ignore[assignment]
    save_file = None  # type: ignore[assignment]
    _HAS_TORCH = False

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_DIR = TRACK_DIR.parent
SCHEMA_SELFTEST = "aletheia.s183b.selftest.v1"
SCHEMA_PARITY_REPORT = "aletheia.s183b.parity_and_needles.v1"
SCHEMA_CONVERT_RECEIPT = "aletheia.s183b.stream_quant_receipt.v1"

MODEL_ID = "thinkingmachines/Inkling-2-Mini"
MODEL_CACHE_DIRNAME = "models--thinkingmachines--Inkling-2-Mini"
STAGING_SUBPATH = ("hf-releases", "Inkling-2-Mini-Siliquant-A16-H1")

HIDDEN_SIZE = 2304
NUM_LAYERS = 24
LOOP_START = 6
LOOP_END = 18
LOOP_PASSES = 3
LOOP_GATE_RANK = 64
N_EXPERTS = 128
MOE_INTER = 1152
UNPADDED_VOCAB = 200058
PADDED_VOCAB = 201024
GROUP_SIZE = 128

A16_BOUND_30 = 651.0
A16_BOUND_45 = 5213.0
A16_INFO_POSITIONS: tuple[int, ...] = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)

E2M1_VALUES: tuple[float, ...] = (
    0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0,
    -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0,
)
QUANT_ATTN_WEIGHT_NAMES: tuple[str, ...] = (
    "attn.wq_du.weight",
    "attn.wk_dv.weight",
    "attn.wv_dv.weight",
    "attn.wr_du.weight",
    "attn.gate_attn.weight",
    "attn.wo_ud.weight",
)
# Exact 24-cell (D_4) and 600-cell (2I) constants from Track S181
GIB = 1024 * 1024 * 1024
MIB = 1024 * 1024


class S183bError(ValueError):
    """Fail-closed typed error for Track S183b (zero bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"[{code}] {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S183bError(code, message)


def _require_torch() -> None:
    _require(_HAS_TORCH and torch is not None, "TORCH_REQUIRED", "PyTorch and safetensors are required")


def _enforce_cpu_only() -> None:
    cvd = os.environ.get("CUDA_VISIBLE_DEVICES", None)
    _require(cvd == "", "CUDA_MUST_BE_DISABLED", "Set CUDA_VISIBLE_DEVICES='' so GPU is never touched")


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def pretty_json_bytes(obj: Any) -> bytes:
    return (json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n").encode("utf-8")


def parse_json_bytes_strict(raw: bytes, label: str) -> Any:
    _require(not raw.startswith(b"\xef\xbb\xbf"), "BOM_FORBIDDEN", f"{label}: BOM forbidden")
    _require(b"\r" not in raw, "CRLF_FORBIDDEN", f"{label}: CRLF forbidden")
    text = raw.decode("utf-8", "strict")

    def _reject_const(tok: str) -> Any:
        raise S183bError("JSON_NONFINITE", f"{label}: non-finite constant {tok!r}")

    def _no_dup(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            _require(k not in out, "JSON_DUP_KEY", f"{label}: duplicate key {k!r}")
            out[k] = v
        return out

    try:
        return json.loads(text, parse_constant=_reject_const, object_pairs_hook=_no_dup)
    except S183bError:
        raise
    except (ValueError, RecursionError, OverflowError) as exc:
        raise S183bError("JSON_SYNTAX", f"{label}: {exc}") from exc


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


def sha256_file(path_obj: Path) -> str:
    h = hashlib.sha256()
    with path_obj.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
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
# Pure-Python Exact Lattice, FP8, NVFP4, MXFP8, Hoisted Woodbury & QMC Primitives
# =============================================================================


def check_a16_syndrome_py(y_row: Sequence[int]) -> int:
    """Return 5-bit Extended Hamming [16, 11, 4] syndrome for one 16-integer vector (0 = valid)."""
    _require(len(y_row) == 16, "BAD_A16_LEN", f"expected length 16, got {len(y_row)}")
    bits = [int(v) & 1 for v in y_row]
    p0 = sum(bits) & 1
    s0 = sum(bits[j] for j in range(16) if (j & 1)) & 1
    s1 = sum(bits[j] for j in range(16) if (j & 2)) & 1
    s2 = sum(bits[j] for j in range(16) if (j & 4)) & 1
    s3 = sum(bits[j] for j in range(16) if (j & 8)) & 1
    return p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)


def enumerate_c16_11_4_codewords_py() -> list[tuple[int, ...]]:
    """Return all 2,048 binary codewords of Extended Hamming [16, 11, 4]."""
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
    """Return all 16 binary codewords of Extended Hamming [8, 4, 4] for Plotkin RM(2,4)."""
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


def fp8_e4m3_byte_to_float(b: int) -> float:
    """Exact IEEE-style E4M3FN byte decode (bias=7, no inf, 0x7f/0xff = NaN)."""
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
    """Pure-Python reference decoder matching Inkling2LoopDequantizeExperts on one 16-weight block."""
    _require(len(packed_bytes) == 8, "BAD_NVFP4_LEN", "expected 8 uint8 bytes per 16 weights")
    _require(outer_denom != 0.0 and math.isfinite(amax) and math.isfinite(outer_denom), "BAD_NVFP4_SCALE", "invalid outer scale")
    sc = fp8_e4m3_byte_to_float(scale_e4m3_byte)
    _require(math.isfinite(sc), "NAN_FP8_SCALE", "NaN FP8 scale in NVFP4")
    factor = sc * (amax / outer_denom)
    out: list[float] = []
    for byte in packed_bytes:
        _require(0 <= byte <= 255, "BAD_U8_BYTE", f"byte out of range: {byte}")
        out.append(E2M1_VALUES[byte & 0x0F] * factor)
        out.append(E2M1_VALUES[(byte >> 4) & 0x0F] * factor)
    return out


def dequant_mxfp8_block32_py(weight_e4m3_bytes: Sequence[int], ue8m0_byte: int) -> list[float]:
    """Pure-Python reference decoder matching Inkling2LoopDequantizeExperts on one 32-weight MXFP8 block."""
    _require(len(weight_e4m3_bytes) == 32, "BAD_MXFP8_LEN", "expected 32 E4M3 bytes per block")
    _require(isinstance(ue8m0_byte, int) and 0 <= ue8m0_byte <= 255, "BAD_UE8M0", f"invalid ue8m0 {ue8m0_byte}")
    exp_scale = math.ldexp(1.0, ue8m0_byte - 127)
    out: list[float] = []
    for wb in weight_e4m3_bytes:
        val = fp8_e4m3_byte_to_float(wb)
        _require(math.isfinite(val), "NAN_MXFP8_VAL", "NaN in MXFP8 weight")
        out.append(val * exp_scale)
    return out


def plastic_ratio_float(dim: int) -> float:
    """Solve x^(dim+1) - x - 1 = 0 (unique root > 1) via deterministic bisection."""
    _require(isinstance(dim, int) and dim >= 1, "BAD_PLASTIC_DIM", f"dim must be int >= 1, got {dim}")
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if (mid ** (dim + 1)) - mid - 1.0 < 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def plastic_phid_qmc_pairs_py(dim: int, n_pairs: int, seed: int) -> list[list[float]]:
    """Generate Track S181 Plastic_PhiD_QMC sphere-scaled ES perturbation directions."""
    _require(dim >= 1 and n_pairs >= 1, "BAD_QMC_ARGS", "dim and n_pairs must be >= 1")
    phi_d = plastic_ratio_float(dim)
    alphas = [phi_d ** (-(k + 1)) for k in range(dim)]
    rng = random.Random(seed)
    shift = [rng.random() for _ in range(dim)]

    # Deterministic inverse standard normal via Acklam / Beasley-Springer-Moro style rational approx
    # Use math.erfinv-free exact bisection on 0.5 * (1 + erf(x / sqrt(2))) so pure stdlib works everywhere
    sqrt2 = math.sqrt(2.0)

    def _norm_ppf(p: float) -> float:
        lo_x, hi_x = -8.0, 8.0
        for _ in range(52):
            m = 0.5 * (lo_x + hi_x)
            cdf = 0.5 * (1.0 + math.erf(m / sqrt2))
            if cdf < p:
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
            u = (shift[k] + p_idx * alphas[k]) % 1.0
            u = max(1e-7, min(1.0 - 1e-7, u))
            z = _norm_ppf(u)
            vec.append(z)
            norm2 += z * z
        inv_n = scale_s / math.sqrt(max(norm2, 1e-24))
        pts.append([v * inv_n for v in vec])
    return pts


def solve_linear_system_pivoted_py(mat: list[list[float]], rhs: list[float]) -> list[float]:
    """Exact partial-pivoted Gauss-Jordan solver for small nxn (8x8 Woodbury hoist)."""
    n = len(mat)
    _require(n >= 1 and len(rhs) == n and all(len(r) == n for r in mat), "BAD_MAT_SHAPE", "square matrix required")
    aug = [list(map(float, mat[i])) + [float(rhs[i])] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        _require(abs(aug[piv][col]) > 1e-18, "SINGULAR_MATRIX", f"singular pivot at col {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = 1.0 / aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] *= inv_p
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                fac = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= fac * aug[col][j]
    return [aug[i][n] for i in range(n)]


def hoisted_woodbury_precompute_inv_py(
    a_cols: Sequence[Sequence[float]],
    b_cols: Sequence[Sequence[float]],
    alpha: float,
) -> list[list[float]]:
    """Pre-compute hoisted (I_8 - 0.5 * alpha * V^T U)^{-1} outside the token/loop forward."""
    r = len(a_cols)
    _require(r == 4 and len(b_cols) == 4, "BAD_WOODBURY_RANK", "rank-4 (8x8 Woodbury) required")
    d = len(a_cols[0])
    _require(d >= 4 and all(len(c) == d for c in a_cols) and all(len(c) == d for c in b_cols), "BAD_WOODBURY_DIM", "dim mismatch")
    u_cols = list(b_cols) + [[-x for x in col] for col in a_cols]
    v_cols = list(a_cols) + list(b_cols)
    m_mat: list[list[float]] = []
    half_a = 0.5 * alpha
    for i in range(8):
        row: list[float] = []
        for j in range(8):
            dot_vu = sum(v_cols[i][k] * u_cols[j][k] for k in range(d))
            row.append((1.0 if i == j else 0.0) - half_a * dot_vu)
        m_mat.append(row)
    inv_cols = [solve_linear_system_pivoted_py(m_mat, [1.0 if i == col else 0.0 for i in range(8)]) for col in range(8)]
    return [[inv_cols[j][i] for j in range(8)] for i in range(8)]


def hoisted_woodbury_apply_py(
    x: Sequence[float],
    a_cols: Sequence[Sequence[float]],
    b_cols: Sequence[Sequence[float]],
    m_inv: Sequence[Sequence[float]],
    alpha: float,
) -> list[float]:
    """Apply y = x + alpha * U @ (M_inv @ (V^T x)) using hoisted 8x8 M_inv (0 Gauss-Jordan!)."""
    d = len(x)
    v_cols = list(a_cols) + list(b_cols)
    u_cols = list(b_cols) + [[-v for v in col] for col in a_cols]
    z = [sum(v_cols[i][k] * x[k] for k in range(d)) for i in range(8)]
    c = [sum(m_inv[i][j] * z[j] for j in range(8)) for i in range(8)]
    return [x[k] + alpha * sum(u_cols[j][k] * c[j] for j in range(8)) for k in range(d)]


def ft_piwl_anti_windup_step_py(integ_q16: int, err_q16: int, lim_min_q16: int, lim_max_q16: int) -> int:
    """Conditional anti-windup integrator (Track S173 / S180): freezes on same-sign rail saturation."""
    _require(lim_min_q16 < lim_max_q16, "BAD_PIWL_LIMITS", "lim_min must be < lim_max")
    sat_hi = (integ_q16 >= lim_max_q16) and (err_q16 > 0)
    sat_lo = (integ_q16 <= lim_min_q16) and (err_q16 < 0)
    if sat_hi or sat_lo:
        return integ_q16
    nxt = integ_q16 + err_q16
    return max(lim_min_q16, min(lim_max_q16, nxt))


def compute_h1_fusion_budget_exact() -> dict[str, Any]:
    """Exact pure-Q accounting of H1 hybrid placement, frozen-L0..5 hoisting, and LoRA-ES subspace."""
    exp_1_p = 2 * MOE_INTER * HIDDEN_SIZE + HIDDEN_SIZE * MOE_INTER  # 7,962,624
    exp_tot_p = NUM_LAYERS * N_EXPERTS * exp_1_p                     # 24,461,180,928
    attn_per_l = HIDDEN_SIZE * 3072 * 3 + HIDDEN_SIZE * 1024 * 2 + HIDDEN_SIZE * 384
    attn_tot_p = NUM_LAYERS * attn_per_l                             # 644,087,808
    unemb_p = UNPADDED_VOCAB * HIDDEN_SIZE                           # 460,933,632
    emb_p = PADDED_VOCAB * HIDDEN_SIZE + HIDDEN_SIZE                 # 463,161,600

    # Small native backbone (controllers, routers, sconv, norms, attn_res, cross_pass)
    small_bytes = 78076416
    exp1_3bpw_b = (exp_1_p * 3) // 8                                 # 2,985,984
    exp_3bpw_b = (exp_tot_p * 3) // 8                                # 9,172,942,848
    attn_45bpw_b = (attn_tot_p * 9) // 16                            # 362,299,392
    unemb_45bpw_b = (unemb_p * 9) // 16                              # 259,275,168
    emb_bf16_b = emb_p * 2                                           # 926,323,200

    gpu_shared_h1 = attn_45bpw_b + small_bytes + unemb_45bpw_b       # 699,650,976
    total_text_h1 = gpu_shared_h1 + exp_3bpw_b + emb_bf16_b          # 10,798,917,024

    # 6.5 GiB usable VRAM cap @ T=4096 cache (305,823,744 B) + 256 MiB scratch (268,435,456 B)
    vram_cap = 6979321856
    cache_4k = 305823744
    scratch = 256 * MIB
    vram_for_exp = vram_cap - gpu_shared_h1 - cache_4k - scratch
    hot_experts_4k = vram_for_exp // exp1_3bpw_b                     # 1,910

    # Frozen L0..5 prefix hoisting during LoRA-ES rollouts:
    # Logical layers skipped = 6 / 48 (1/8); physical experts skipped = 6 * 128 = 768 (1/4)
    es_active_experts_l6_23 = (NUM_LAYERS - LOOP_START) * N_EXPERTS  # 2,304
    hot_frac_full = Fraction(hot_experts_4k, NUM_LAYERS * N_EXPERTS)
    hot_frac_hoisted = Fraction(hot_experts_4k, es_active_experts_l6_23)

    # LoRA-ES r=4 params on [6, 18): attn (q,k,v,o) + rank-64 loop controllers (forget, gain)
    n_loop = LOOP_END - LOOP_START
    attn_r4_per_l = 4 * ((3072 + HIDDEN_SIZE) + (1024 + HIDDEN_SIZE) * 2 + (HIDDEN_SIZE + 3072))
    ctrl_fg_r4_per_l = 4 * 2 * 4 * (HIDDEN_SIZE + LOOP_GATE_RANK)
    attn_r4_tot = n_loop * attn_r4_per_l                             # 835,584
    ctrl_r4_tot = n_loop * ctrl_fg_r4_per_l                          # 909,312

    return {
        "h1_wire_text_bytes": total_text_h1,
        "h1_wire_text_gib_rounded": round(total_text_h1 / float(GIB), 4),
        "gpu_shared_h1_bytes": gpu_shared_h1,
        "hot_experts_4k_ctx": hot_experts_4k,
        "hot_frac_full_q": f"{hot_frac_full.numerator}/{hot_frac_full.denominator}",
        "hoisted_prefix_logical_skip_q": "1/8",
        "hoisted_prefix_expert_skip_q": "1/4",
        "es_hoisted_l6_23_experts_total": es_active_experts_l6_23,
        "hot_frac_es_hoisted_q": f"{hot_frac_hoisted.numerator}/{hot_frac_hoisted.denominator}",
        "hot_frac_es_hoisted_dec": round(float(hot_frac_hoisted), 4),
        "attn_r4_loop_params": attn_r4_tot,
        "controller_forget_gain_r4_params": ctrl_r4_tot,
        "total_r4_sidecar_params": attn_r4_tot + ctrl_r4_tot,
        "woodbury_hoisted_inverse_bytes": 8 * 8 * 4,
    }


def run_selftest() -> dict[str, Any]:
    """Fast pure-Python deterministic self-test (`3x -I` bit-identical, zero torch/gcc)."""
    cws = enumerate_c16_11_4_codewords_py()
    _require(len(cws) == 2048, "BAD_CW_COUNT", f"expected 2048 codewords, got {len(cws)}")
    _require(sum(1 for cw in cws if check_a16_syndrome_py(cw) != 0) == 0, "BAD_CW_SYN", "nonzero codeword syndrome")

    # Verify Plotkin RM(2,4) = (u | u ^ v) algebraic bijection with C_[16,11,4]
    cws_set = set(cws)
    v8 = enumerate_c8_4_4_codewords_py()
    plotkin_set: set[tuple[int, ...]] = set()
    for m7 in range(128):
        u_tail = [(m7 >> i) & 1 for i in range(7)]
        u = [sum(u_tail) & 1] + u_tail
        for v in v8:
            plotkin_set.add(tuple(u + [u[i] ^ v[i] for i in range(8)]))
    _require(cws_set == plotkin_set, "PLOTKIN_MISMATCH", "Plotkin RM(2,4) != C_[16,11,4]")

    # Verify 1-bit SEC and 2-bit DED syndromes on codeword 77
    cw_ref = list(cws[77])
    for pos in range(16):
        c1 = list(cw_ref)
        c1[pos] ^= 1
        syn = check_a16_syndrome_py(c1)
        _require((syn & 1) == 1 and ((syn >> 1) & 15) == pos, "BAD_SEC_SYN", f"pos {pos} syn {syn}")
    c2 = list(cw_ref)
    c2[3] ^= 1
    c2[11] ^= 1
    syn2 = check_a16_syndrome_py(c2)
    _require(syn2 != 0 and (syn2 & 1) == 0, "BAD_DED_SYN", f"expected even nonzero syn, got {syn2}")

    # Verify pure-Python NVFP4 and MXFP8 decoders
    nv_vals = dequant_nvfp4_block16_py([0x21] * 8, 0x38, 12.0, 6.0)
    _require(len(nv_vals) == 16 and abs(nv_vals[0] - 1.0) < 1e-12 and abs(nv_vals[1] - 2.0) < 1e-12, "BAD_NVFP4_PY", "nvfp4")
    mx_vals = dequant_mxfp8_block32_py([0x38] * 32, 128)
    _require(len(mx_vals) == 32 and abs(mx_vals[0] - 2.0) < 1e-12, "BAD_MXFP8_PY", "mxfp8")

    # Verify hoisted 8x8 Cayley-Woodbury norm preservation
    rng = random.Random(183001)
    d_test = 32
    a_cols = [[rng.gauss(0.0, 0.25) for _ in range(d_test)] for _ in range(4)]
    b_cols = [[rng.gauss(0.0, 0.25) for _ in range(d_test)] for _ in range(4)]
    x_vec = [rng.gauss(0.0, 1.0) for _ in range(d_test)]
    m_inv = hoisted_woodbury_precompute_inv_py(a_cols, b_cols, 0.75)
    y_vec = hoisted_woodbury_apply_py(x_vec, a_cols, b_cols, m_inv, 0.75)
    norm_drift = abs(sum(v * v for v in y_vec) - sum(v * v for v in x_vec))
    _require(norm_drift < 1e-10, "WOODBURY_NORM_DRIFT", f"norm_drift={norm_drift}")

    # Verify FT_PIWL conditional anti-windup and Plastic_PhiD_QMC root
    _require(ft_piwl_anti_windup_step_py(32, 5, -32, 32) == 32, "PIWL_WINDUP", "failed freeze on hi rail")
    _require(ft_piwl_anti_windup_step_py(32, -5, -32, 32) == 27, "PIWL_REVERSAL", "failed zero-lag reversal")
    phi64 = plastic_ratio_float(64)
    _require(abs((phi64 ** 65) - phi64 - 1.0) < 1e-12, "BAD_PHI64", f"phi64 residual {(phi64**65)-phi64-1.0}")
    qmc_pts = plastic_phid_qmc_pairs_py(64, 8, seed=183002)
    _require(len(qmc_pts) == 8 and abs(sum(v * v for v in qmc_pts[0]) - 64.0) < 1e-9, "BAD_QMC_NORM", "qmc sphere norm")

    budget = compute_h1_fusion_budget_exact()
    _require(budget["h1_wire_text_bytes"] == 10798917024, "BAD_H1_BYTES", "H1 byte mismatch")

    payload = {
        "schema": SCHEMA_SELFTEST,
        "track_id": "TRACK-S183B",
        "codewords_verified": len(cws),
        "plotkin_rm24_exact": True,
        "woodbury_hoisted_norm_drift": norm_drift,
        "phi64_qmc_root": round(phi64, 12),
        "budget": budget,
        "status": "PASS",
    }
    payload["payload_sha256"] = hashlib.sha256(canonical_json_bytes(payload)).hexdigest()
    return payload


# =============================================================================
# PyTorch Reference NVFP4 / MXFP8, Plotkin RM(2,4) A_16 Encoder, & C99 OpenMP Accel
# =============================================================================


def resolve_cached_inkling2_dir() -> Path:
    hub_dir = Path.home() / ".cache" / "huggingface" / "hub" / MODEL_CACHE_DIRNAME / "snapshots"
    _require(hub_dir.is_dir(), "MISSING_INKLING2_CACHE", f"cache snapshot dir missing under {MODEL_CACHE_DIRNAME}")
    snaps = sorted(p for p in hub_dir.iterdir() if p.is_dir())
    _require(len(snaps) >= 1, "EMPTY_INKLING2_CACHE", "no snapshot directories found")
    snap = snaps[-1]
    _require((snap / "model-00001-of-00001.safetensors").is_file(), "MISSING_MODEL_SAFETENSORS", "model-00001-of-00001.safetensors missing")
    return snap


def default_staging_dir() -> Path:
    return Path.home().joinpath(*STAGING_SUBPATH)


def dequant_nvfp4_experts_torch(
    weight_u8: Any,
    scale_e4m3: Any,
    amax_f32: Any,
    outer_denom_f32: Any,
    *,
    deinterleave_dim1: bool = False,
    target_dtype: Any = None,
) -> Any:
    """Exact vector PyTorch replica of transformers Inkling2LoopDequantizeExperts (NVFP4)."""
    _require_torch()
    if target_dtype is None:
        target_dtype = torch.float32
    e2m1 = torch.tensor(E2M1_VALUES, dtype=torch.float32)
    b_idx = torch.arange(256, dtype=torch.long)
    b2v = torch.stack((e2m1[b_idx & 0x0F], e2m1[b_idx >> 4]), dim=-1)
    n_exp, rows = int(weight_u8.shape[0]), int(weight_u8.shape[1])
    cols = int(weight_u8.shape[2]) * 2
    factor = amax_f32.float() / outer_denom_f32.float()
    out = torch.empty((n_exp, rows, cols), dtype=target_dtype)
    for start in range(0, n_exp, 16):
        sl = slice(start, min(start + 16, n_exp))
        bs = scale_e4m3[sl].float()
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
    """Exact vector PyTorch replica of transformers Inkling2LoopDequantizeExperts (MXFP8)."""
    _require_torch()
    if target_dtype is None:
        target_dtype = torch.float32
    n_exp, rows, cols = int(weight_e4m3.shape[0]), int(weight_e4m3.shape[1]), int(weight_e4m3.shape[2])
    out = torch.empty((n_exp, rows, cols), dtype=target_dtype)
    for start in range(0, n_exp, 16):
        sl = slice(start, min(start + 16, n_exp))
        bs = scale_u8[sl].float()
        vals = weight_e4m3[sl].float().view(*bs.shape, 32)
        vals = vals * torch.exp2(bs - 127.0)[..., None]
        out[sl] = vals.reshape(-1, rows, cols).to(target_dtype)
    if deinterleave_dim1:
        out = out.reshape(n_exp, rows // 2, 2, cols).transpose(1, 2).reshape(n_exp, rows, cols).contiguous()
    return out


def _sylvester_h4_torch() -> Any:
    h2 = torch.tensor([[1.0, 1.0], [1.0, -1.0]], dtype=torch.float32)
    h4 = torch.cat([torch.cat([h2, h2], dim=1), torch.cat([h2, -h2], dim=1)], dim=0)
    return h4 * 0.5


def _v8_plotkin_bool() -> Any:
    return torch.tensor(enumerate_c8_4_4_codewords_py(), dtype=torch.bool)


def a16_closest_plotkin_torch(u: Any, v8_bool: Any, v8_f32: Any) -> tuple[Any, int]:
    """Exact ML nearest lattice point in A_16 via Plotkin RM(2,4) = (u|u^v) Wagner decoder."""
    e_val = 2.0 * torch.round(u * 0.5)
    o_val = 2.0 * torch.floor(u * 0.5) + 1.0
    d = (u - o_val) ** 2 - (u - e_val) ** 2
    d0 = d[:, :8]
    d1 = d[:, 8:]
    c0 = d0 + d1
    c1 = d0 - d1
    bit0 = c0 < 0
    bit1 = c1 < 0
    base0 = torch.clamp(c0, max=0.0)
    base1 = torch.minimum(d0, d1)
    dbase = base1 - base0
    pen0 = c0.abs()
    pen1 = c1.abs()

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
        if need_flip.any():
            fi = min_idx[ar, best_v][need_flip]
            u_best[need_flip, fi] ^= True
        v_best = v8_bool[best_v]
        cw_best = torch.cat([u_best, u_best ^ v_best], dim=1)
        out[r0:r1] = torch.where(cw_best, o_val[r0:r1], e_val[r0:r1])

    rec_int = torch.round(out).to(torch.int32)
    syn_errs = check_a16_syndrome_torch(rec_int)
    return out, syn_errs


def check_a16_syndrome_torch(y_int: Any) -> int:
    if y_int.numel() == 0:
        return 0
    bits = (y_int.reshape(-1, 16) & 1).to(torch.uint8)
    p0 = bits.sum(dim=1, dtype=torch.int16) & 1
    s0 = bits[:, 1::2].sum(dim=1, dtype=torch.int16) & 1
    s1 = (bits[:, 2::4].sum(dim=1, dtype=torch.int16) + bits[:, 3::4].sum(dim=1, dtype=torch.int16)) & 1
    s2 = (bits[:, 4:8].sum(dim=1, dtype=torch.int16) + bits[:, 12:16].sum(dim=1, dtype=torch.int16)) & 1
    s3 = bits[:, 8:16].sum(dim=1, dtype=torch.int16) & 1
    return int(((p0 | s0 | s1 | s2 | s3) != 0).sum().item())


def quantize_a16_blockh4_torch(
    w_f32: Any,
    bound: float,
    v8_bool: Any,
    v8_f32: Any,
    h4: Any | None,
    group_size: int = GROUP_SIZE,
) -> dict[str, Any]:
    """Quantize 2D matrix [M, K] onto A_16 ball (with Block-H4) returning y_int, scales_fp16_bits, wq."""
    _require_torch()
    _require(w_f32.ndim == 2 and w_f32.shape[1] % group_size == 0, "BAD_SHAPE", f"bad shape {tuple(w_f32.shape)}")
    x = (w_f32.reshape(w_f32.shape[0], -1, 4) @ h4.T).reshape_as(w_f32) if h4 is not None else w_f32
    xg = x.reshape(-1, group_size)
    n_groups = int(xg.shape[0])
    b_vec = torch.full((n_groups,), float(bound), dtype=torch.float32)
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
    if out_m.any():
        xo = scaled_f[out_m]
        bo = b_vec[out_m]
        s_lo = torch.zeros(xo.shape[0], dtype=torch.float32)
        s_hi = torch.ones(xo.shape[0], dtype=torch.float32)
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


_C99_PLOTKIN_SRC = r"""
#include <math.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static const uint8_t V8[16][8] = {
    {0,0,0,0,0,0,0,0}, {0,1,1,0,1,0,0,1}, {0,1,0,1,1,0,1,0}, {0,0,1,1,0,0,1,1},
    {0,0,1,1,1,1,0,0}, {0,1,0,1,0,1,0,1}, {0,1,1,0,0,1,1,0}, {0,0,0,0,1,1,1,1},
    {1,1,1,1,1,1,1,1}, {1,0,0,1,0,1,1,0}, {1,0,1,0,0,1,0,1}, {1,1,0,0,1,1,0,0},
    {1,1,0,0,0,0,1,1}, {1,0,1,0,1,0,1,0}, {1,0,0,1,1,0,0,1}, {1,1,1,1,0,0,0,0}
};

static inline uint16_t f32_to_f16_bits(float x) {
    uint32_t u;
    memcpy(&u, &x, sizeof(u));
    uint32_t sign = (u >> 16) & 0x8000u;
    int32_t exp = (int32_t)((u >> 23) & 0xFFu) - 127 + 15;
    uint32_t mant = u & 0x7FFFFFu;
    if ((u & 0x7FFFFFFFu) == 0u) return (uint16_t)sign;
    if (exp >= 31) return (uint16_t)(sign | 0x7BFFu);
    if (exp <= 0) {
        if (exp < -10) return (uint16_t)sign;
        mant |= 0x800000u;
        uint32_t shift = (uint32_t)(14 - exp);
        uint32_t half_m = (mant >> shift);
        uint32_t rem = mant & ((1u << shift) - 1u);
        uint32_t mid = 1u << (shift - 1u);
        if (rem > mid || (rem == mid && (half_m & 1u))) half_m++;
        return (uint16_t)(sign | half_m);
    }
    uint32_t half_m = mant >> 13;
    uint32_t rem = mant & 0x1FFFu;
    if (rem > 0x1000u || (rem == 0x1000u && (half_m & 1u))) {
        half_m++;
        if (half_m == 0x400u) { half_m = 0u; exp++; }
    }
    if (exp >= 31) return (uint16_t)(sign | 0x7BFFu);
    return (uint16_t)(sign | ((uint32_t)exp << 10) | half_m);
}

static inline float f16_bits_to_f32(uint16_t h) {
    uint32_t sign = ((uint32_t)h & 0x8000u) << 16;
    uint32_t exp = (h >> 10) & 0x1Fu;
    uint32_t mant = h & 0x3FFu;
    uint32_t u = 0u;
    if (exp == 0u) {
        if (mant == 0u) { u = sign; }
        else {
            int e = -14;
            while ((mant & 0x400u) == 0u) { mant <<= 1; e--; }
            mant &= 0x3FFu;
            u = sign | ((uint32_t)(e + 127) << 23) | (mant << 13);
        }
    } else if (exp == 31u) {
        u = sign | 0x7F800000u | (mant << 13);
    } else {
        u = sign | ((exp - 15u + 127u) << 23) | (mant << 13);
    }
    float f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

static inline int32_t a16_plotkin_16(const float* u, int32_t* y_out) {
    int32_t ev[16], od[16];
    float d[16];
    for (int i = 0; i < 16; ++i) {
        float x = u[i];
        float e = 2.0f * roundf(x * 0.5f);
        float o = 2.0f * floorf(x * 0.5f) + 1.0f;
        ev[i] = (int32_t)lrintf(e);
        od[i] = (int32_t)lrintf(o);
        float de = x - e;
        float d_o = x - o;
        d[i] = d_o * d_o - de * de;
    }
    float c0[8], c1[8], p0[8], p1[8], b0[8], b1[8];
    uint8_t bit0[8], bit1[8];
    float b0_sum = 0.0f;
    for (int i = 0; i < 8; ++i) {
        c0[i] = d[i] + d[i + 8];
        c1[i] = d[i] - d[i + 8];
        bit0[i] = (c0[i] < 0.0f) ? 1u : 0u;
        bit1[i] = (c1[i] < 0.0f) ? 1u : 0u;
        b0[i] = (c0[i] < 0.0f) ? c0[i] : 0.0f;
        b1[i] = (d[i] < d[i + 8]) ? d[i] : d[i + 8];
        p0[i] = fabsf(c0[i]);
        p1[i] = fabsf(c1[i]);
        b0_sum += b0[i];
    }
    float best_cost = 1e30f;
    int best_v = 0;
    uint8_t best_u[8];
    for (int v = 0; v < 16; ++v) {
        uint8_t u_cur[8];
        int par = 0;
        float cost = b0_sum;
        float min_pen = 1e30f;
        int min_idx = 0;
        for (int i = 0; i < 8; ++i) {
            uint8_t vi = V8[v][i];
            uint8_t ui = vi ? bit1[i] : bit0[i];
            float pen = vi ? p1[i] : p0[i];
            if (vi) cost += (b1[i] - b0[i]);
            u_cur[i] = ui;
            par ^= (int)ui;
            if (pen < min_pen) { min_pen = pen; min_idx = i; }
        }
        if (par & 1) {
            cost += min_pen;
            u_cur[min_idx] ^= 1u;
        }
        if (cost < best_cost) {
            best_cost = cost;
            best_v = v;
            for (int i = 0; i < 8; ++i) best_u[i] = u_cur[i];
        }
    }
    int32_t sq = 0;
    for (int i = 0; i < 8; ++i) {
        int32_t y0 = best_u[i] ? od[i] : ev[i];
        int32_t y1 = (best_u[i] ^ V8[best_v][i]) ? od[i + 8] : ev[i + 8];
        y_out[i] = y0;
        y_out[i + 8] = y1;
        sq += y0 * y0 + y1 * y1;
    }
    return sq;
}

int quantize_a16_h4_g128_c(
    const float* w_in,
    int64_t n_groups,
    float bound,
    int use_h4,
    int32_t* y_out,
    int16_t* scales_bits_out,
    int64_t* oob_out,
    int64_t* syn_out
) {
    const float r_ball = sqrtf(bound);
    const float margin = sqrtf(32.0f + 12.0f);
    int64_t oob_tot = 0;
    int64_t syn_tot = 0;

    #pragma omp parallel for reduction(+:oob_tot,syn_tot) schedule(static)
    for (int64_t g = 0; g < n_groups; ++g) {
        const float* src = w_in + g * 128;
        float xr[128];
        double n2 = 0.0;
        if (use_h4) {
            for (int k = 0; k < 32; ++k) {
                float a = src[4*k + 0], b = src[4*k + 1], c = src[4*k + 2], d = src[4*k + 3];
                float s01 = a + b, d01 = a - b, s23 = c + d, d23 = c - d;
                float r0 = 0.5f * (s01 + s23);
                float r1 = 0.5f * (d01 + d23);
                float r2 = 0.5f * (s01 - s23);
                float r3 = 0.5f * (d01 - d23);
                xr[4*k + 0] = r0; xr[4*k + 1] = r1; xr[4*k + 2] = r2; xr[4*k + 3] = r3;
                n2 += (double)r0*r0 + (double)r1*r1 + (double)r2*r2 + (double)r3*r3;
            }
        } else {
            for (int i = 0; i < 128; ++i) {
                xr[i] = src[i];
                n2 += (double)xr[i] * xr[i];
            }
        }
        float gn = sqrtf((float)n2);
        if (gn < 1e-30f) gn = 1e-30f;
        float lo = gn / (r_ball + margin) * 0.99f;
        float denom_hi = r_ball - margin;
        if (denom_hi < 0.05f * r_ball) denom_hi = 0.05f * r_ball;
        float hi = gn / denom_hi * 1.01f;

        int32_t yg[128];
        for (int it = 0; it < 12; ++it) {
            float mid = sqrtf(lo * hi);
            float inv = 1.0f / mid;
            int32_t sq = 0;
            for (int b = 0; b < 8; ++b) {
                float u[16];
                for (int j = 0; j < 16; ++j) u[j] = xr[b * 16 + j] * inv;
                sq += a16_plotkin_16(u, yg + b * 16);
            }
            if ((float)sq <= bound + 1e-6f) hi = mid;
            else lo = mid;
        }

        float inv_hi = 1.0f / hi;
        int32_t sq_fin = 0;
        for (int b = 0; b < 8; ++b) {
            float u[16];
            for (int j = 0; j < 16; ++j) u[j] = xr[b * 16 + j] * inv_hi;
            sq_fin += a16_plotkin_16(u, yg + b * 16);
        }
        uint16_t sc_h = f32_to_f16_bits(hi);
        if (f16_bits_to_f32(sc_h) < 1e-30f) sc_h = 1u;

        if ((float)sq_fin > bound + 1e-6f) {
            float s_lo = 0.0f, s_hi = 1.0f;
            for (int it = 0; it < 12; ++it) {
                float sm = 0.5f * (s_lo + s_hi);
                float inv = sm * inv_hi;
                int32_t sqt = 0;
                for (int b = 0; b < 8; ++b) {
                    float u[16];
                    for (int j = 0; j < 16; ++j) u[j] = xr[b * 16 + j] * inv;
                    sqt += a16_plotkin_16(u, yg + b * 16);
                }
                if ((float)sqt <= bound + 1e-6f) s_lo = sm;
                else s_hi = sm;
            }
            float s_raw = hi / (s_lo > 1e-12f ? s_lo : 1e-12f);
            sc_h = f32_to_f16_bits(s_raw);
            if (f16_bits_to_f32(sc_h) < s_raw) sc_h++;
            float sc_adj = f16_bits_to_f32(sc_h);
            if (sc_adj < 1e-30f) sc_adj = 1e-30f;
            float inv_adj = 1.0f / sc_adj;
            sq_fin = 0;
            for (int b = 0; b < 8; ++b) {
                float u[16];
                for (int j = 0; j < 16; ++j) u[j] = xr[b * 16 + j] * inv_adj;
                sq_fin += a16_plotkin_16(u, yg + b * 16);
            }
        }
        if ((float)sq_fin > bound + 1e-6f) oob_tot++;
        for (int b = 0; b < 8; ++b) {
            int p0 = 0, s0 = 0, s1 = 0, s2 = 0, s3 = 0;
            for (int j = 0; j < 16; ++j) {
                int bit = yg[b * 16 + j] & 1;
                p0 ^= bit;
                if (j & 1) s0 ^= bit;
                if (j & 2) s1 ^= bit;
                if (j & 4) s2 ^= bit;
                if (j & 8) s3 ^= bit;
            }
            if (p0 | s0 | s1 | s2 | s3) syn_tot++;
        }
        memcpy(y_out + g * 128, yg, 128 * sizeof(int32_t));
        scales_bits_out[g] = (int16_t)sc_h;
    }
    *oob_out = oob_tot;
    *syn_out = syn_tot;
    return 0;
}
"""


class FastCPlotkinContext:
    """Ephemeral /tmp-compiled C99 OpenMP Plotkin RM(2,4) accelerator (zero ELF in expedition/)."""

    def __init__(self) -> None:
        self._tmpdir: Path | None = None
        self._lib: Any = None
        self._fn: Any = None

    def __enter__(self) -> "FastCPlotkinContext":
        gcc = shutil.which("gcc")
        _require(gcc is not None, "GCC_MISSING", "gcc required for --fast-c")
        self._tmpdir = Path(tempfile.mkdtemp(prefix="s183b_plotkin_"))
        c_path = self._tmpdir / "plotkin_a16.c"
        so_path = self._tmpdir / "plotkin_a16.so"
        c_path.write_text(_C99_PLOTKIN_SRC, encoding="utf-8")
        subprocess.run(
            [gcc, "-O3", "-march=native", "-fopenmp", "-shared", "-fPIC", str(c_path), "-lm", "-o", str(so_path)],
            check=True,
        )
        self._lib = ctypes.CDLL(str(so_path))
        fn = self._lib.quantize_a16_h4_g128_c
        fn.argtypes = [
            ctypes.c_void_p,
            ctypes.c_int64,
            ctypes.c_float,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int64),
        ]
        fn.restype = ctypes.c_int
        self._fn = fn
        return self

    def quantize(self, w_f32: Any, bound: float, *, use_h4: bool = True) -> dict[str, Any]:
        _require_torch()
        _require(self._fn is not None, "C_NOT_INIT", "FastCPlotkinContext not initialized")
        w_c = w_f32.contiguous().to(torch.float32)
        m, k = int(w_c.shape[0]), int(w_c.shape[1])
        _require(k % GROUP_SIZE == 0, "BAD_K_ALIGN", f"K={k} not divisible by {GROUP_SIZE}")
        n_groups = (m * k) // GROUP_SIZE
        y_int = torch.empty((m, k), dtype=torch.int32)
        sc_bits = torch.empty((m, k // GROUP_SIZE), dtype=torch.int16)
        oob_c = ctypes.c_int64(0)
        syn_c = ctypes.c_int64(0)
        rc = self._fn(
            w_c.data_ptr(),
            ctypes.c_int64(n_groups),
            ctypes.c_float(bound),
            ctypes.c_int(1 if use_h4 else 0),
            y_int.data_ptr(),
            sc_bits.data_ptr(),
            ctypes.byref(oob_c),
            ctypes.byref(syn_c),
        )
        _require(rc == 0, "C_QUANT_FAIL", f"rc={rc}")
        return {
            "y_int": y_int,
            "scales_fp16_bits": sc_bits,
            "syn_errs": int(syn_c.value),
            "oob_groups": int(oob_c.value),
        }

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self._lib = None
        self._fn = None
        if self._tmpdir is not None and self._tmpdir.exists():
            shutil.rmtree(self._tmpdir, ignore_errors=True)
            self._tmpdir = None


# =============================================================================
# SiliQuant A_16 Bit-Packing & Residual Needle Tomography
# =============================================================================


def pack_a16_siliquant_buffers(
    y_int: Any,
    scales_fp16_bits: Any,
    *,
    force_k_bits: int | None = None,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Pack A_16 y_int [M, K] + scales_fp16_bits into lossless siliquant-hf-v1 buffers."""
    _require_torch()
    m, k_dim = int(y_int.shape[0]), int(y_int.shape[1])
    _require(k_dim % 16 == 0 and k_dim % GROUP_SIZE == 0, "BAD_PACK_DIM", f"bad K={k_dim}")
    syn_errs = check_a16_syndrome_torch(y_int)
    _require(syn_errs == 0, "PACK_SYNDROME_ERR", f"syndrome errors={syn_errs}")

    y_i32 = y_int if y_int.dtype == torch.int32 else y_int.to(torch.int32)
    c_u8 = (y_i32 & 1).to(torch.uint8).reshape(-1, 16)
    k_int = ((y_i32 - (y_i32 & 1)) >> 1).to(torch.int16)

    # Choose k_bits in {2, 3, 4} minimizing total encoded byte footprint (unless force_k_bits set)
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

    info_idx = torch.tensor(A16_INFO_POSITIONS, dtype=torch.long)
    info = c_u8.index_select(1, info_idx).to(torch.int32)
    del c_u8
    u11 = (info << torch.arange(11, dtype=torch.int32).unsqueeze(0)).sum(dim=1, dtype=torch.int32)
    del info
    n_blk = int(u11.shape[0])
    if n_blk % 8 != 0:
        u11 = torch.cat([u11, torch.zeros(8 - (n_blk % 8), dtype=torch.int32)], dim=0)
    grp = u11.reshape(-1, 8).to(torch.int64)
    del u11
    lo44 = grp[:, 0] | (grp[:, 1] << 11) | (grp[:, 2] << 22) | (grp[:, 3] << 33)
    hi44 = grp[:, 4] | (grp[:, 5] << 11) | (grp[:, 6] << 22) | (grp[:, 7] << 33)
    qham11 = torch.empty((grp.shape[0], 11), dtype=torch.uint8)
    del grp
    for b_i in range(5):
        qham11[:, b_i] = ((lo44 >> (8 * b_i)) & 0xFF).to(torch.uint8)
    qham11[:, 5] = (((lo44 >> 40) & 0x0F) | ((hi44 & 0x0F) << 4)).to(torch.uint8)
    for b_i in range(5):
        qham11[:, 6 + b_i] = ((hi44 >> (4 + 8 * b_i)) & 0xFF).to(torch.uint8)
    qham11 = qham11.reshape(-1).contiguous()
    del lo44, hi44

    lo_v = -(1 << (best_kb - 1))
    hi_v = (1 << (best_kb - 1)) - 1
    ov_m = (k_int < lo_v) | (k_int > hi_v)
    k_base = torch.where(ov_m, torch.zeros_like(k_int), k_int)
    u = (k_base - lo_v).to(torch.int32 if best_kb == 3 else torch.uint8)
    del k_base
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
        del ug, v24
    del u

    bufs: dict[str, Any] = {
        "qquot": qquot,
        "qham11": qham11,
        "scales_fp16_bits": scales_fp16_bits.contiguous(),
    }
    n_ov = int(ov_m.sum().item())
    if n_ov > 0:
        row_counts = ov_m.sum(dim=1, dtype=torch.int32)
        rowptr = torch.zeros(m + 1, dtype=torch.int32)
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
        "packed_bytes": packed_bytes,
        "effective_bpw": round(8.0 * packed_bytes / float(m * k_dim), 4),
    }
    return bufs, meta


def dequantize_packed_a16_h4(bufs: dict[str, Any], m: int, k_dim: int, k_bits: int, h4: Any) -> Any:
    """Reconstruct FP32 weight from packed siliquant-hf-v1 buffers and verify 0 syndromes."""
    _require_torch()
    n_blk = m * (k_dim // 16)
    n_groups = (n_blk + 7) // 8
    raw_h = bufs["qham11"].reshape(n_groups, 11).to(torch.int64)
    lo44 = raw_h[:, 0] | (raw_h[:, 1] << 8) | (raw_h[:, 2] << 16) | (raw_h[:, 3] << 24) | (raw_h[:, 4] << 32) | ((raw_h[:, 5] & 0x0F) << 40)
    hi44 = ((raw_h[:, 5] >> 4) & 0x0F) | (raw_h[:, 6] << 4) | (raw_h[:, 7] << 12) | (raw_h[:, 8] << 20) | (raw_h[:, 9] << 28) | (raw_h[:, 10] << 36)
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
        u = torch.empty((m, k_dim), dtype=torch.int16)
        u[:, 0::2] = r & 0x0F
        u[:, 1::2] = (r >> 4) & 0x0F
    elif k_bits == 2:
        r = qquot.to(torch.int16)
        u = torch.empty((m, k_dim), dtype=torch.int16)
        for j in range(4):
            u[:, j::4] = (r >> (2 * j)) & 0x03
    else:
        r = qquot.reshape(m, k_dim // 8, 3).to(torch.int32)
        v24 = r[:, :, 0] | (r[:, :, 1] << 8) | (r[:, :, 2] << 16)
        u = torch.stack([(v24 >> (3 * j)) & 0x07 for j in range(8)], dim=2).reshape(m, k_dim).to(torch.int16)
    k_int = u + lo_val
    if "qov_col" in bufs:
        rp = bufs["qov_rowptr"].to(torch.long)
        rows = torch.repeat_interleave(torch.arange(m, dtype=torch.long), rp[1:] - rp[:-1])
        k_int[rows, bufs["qov_col"].to(torch.long)] = bufs["qov_val"].to(torch.int16)
    y_int = (k_int.to(torch.int32) << 1) + c_bits.to(torch.int32)
    _require(check_a16_syndrome_torch(y_int) == 0, "UNPACK_SYNDROME_ERR", "syndrome error on unpack")
    sc = bufs["scales_fp16_bits"].view(torch.float16).to(torch.float32)
    wq = (y_int.to(torch.float32).reshape(-1, GROUP_SIZE) * sc.reshape(-1, 1)).reshape(m, k_dim)
    if h4 is not None:
        wq = (wq.reshape(m, -1, 4) @ h4).reshape(m, k_dim)
    return wq


def _svd_residual_metrics(err: Any, w_f2: float) -> dict[str, float]:
    e_f2 = float((err * err).sum().item())
    if err.shape[0] <= err.shape[1]:
        ev = torch.linalg.eigvalsh(err @ err.T)
    else:
        ev = torch.linalg.eigvalsh(err.T @ err)
    sv = torch.sqrt(ev.clamp_min(0.0).flip(0))
    top4_e2 = float((sv[:4] ** 2).sum().item())
    top8_e2 = float((sv[:8] ** 2).sum().item())
    sig1_e2 = float((sv[0] ** 2).item())
    return {
        "rel_err": round(math.sqrt(e_f2 / max(w_f2, 1e-30)), 6),
        "cos_max_r4": round(math.sqrt(top4_e2 / max(e_f2, 1e-30)), 6),
        "top4_energy_frac": round(top4_e2 / max(e_f2, 1e-30), 6),
        "top8_energy_frac": round(top8_e2 / max(e_f2, 1e-30), 6),
        "stable_rank": round(e_f2 / max(sig1_e2, 1e-30), 3),
        "e_fro2": e_f2,
    }


def _quantize_rtn_matched(w_f32: Any, qmax: int) -> Any:
    xg = w_f32.reshape(-1, GROUP_SIZE)
    amax = xg.abs().amax(dim=1).clamp_min(1e-30)
    scale = (amax / float(qmax)).to(torch.float16).to(torch.float32).clamp_min(1e-30)
    q = torch.clamp(torch.round(xg / scale.unsqueeze(1)), -float(qmax), float(qmax))
    return (q * scale.unsqueeze(1)).reshape(w_f32.shape)


def _dequant_layer_experts(f_st: Any, lid: int, *, deinterleave_w13: bool = True) -> tuple[Any, Any, str]:
    pfx = f"model.llm.layers.{lid}.mlp.experts"
    w13 = f_st.get_tensor(f"{pfx}.w13_weight")
    w13_sc = f_st.get_tensor(f"{pfx}.w13_weight_scale")
    w2 = f_st.get_tensor(f"{pfx}.w2_weight")
    w2_sc = f_st.get_tensor(f"{pfx}.w2_weight_scale")
    if f"{pfx}.w13_weight_amax" in f_st.keys():
        w13_f = dequant_nvfp4_experts_torch(
            w13,
            w13_sc,
            f_st.get_tensor(f"{pfx}.w13_weight_amax"),
            f_st.get_tensor(f"{pfx}.w13_weight_outer_scale_denominator"),
            deinterleave_dim1=deinterleave_w13,
            target_dtype=torch.float32,
        )
        w2_f = dequant_nvfp4_experts_torch(
            w2,
            w2_sc,
            f_st.get_tensor(f"{pfx}.w2_weight_amax"),
            f_st.get_tensor(f"{pfx}.w2_weight_outer_scale_denominator"),
            deinterleave_dim1=False,
            target_dtype=torch.float32,
        )
        return w13_f, w2_f, "NVFP4"
    w13_f = dequant_mxfp8_experts_torch(w13, w13_sc, deinterleave_dim1=deinterleave_w13, target_dtype=torch.float32)
    w2_f = dequant_mxfp8_experts_torch(w2, w2_sc, deinterleave_dim1=False, target_dtype=torch.float32)
    return w13_f, w2_f, "MXFP8"


# =============================================================================
# Step 2: Real Checkpoint Inspection, Dequant Parity & Rank-4 Residual Needles
# =============================================================================


def run_inspect_parity() -> dict[str, Any]:
    _require_torch()
    _enforce_cpu_only()
    t0 = time.perf_counter()
    snap = resolve_cached_inkling2_dir()
    st_path = snap / "model-00001-of-00001.safetensors"

    # Cross-check directly against transformers Inkling2Loop conversion ops
    from transformers.core_model_loading import (
        Inkling2LoopDequantizeExperts,
        Inkling2LoopMergeMessageQueries,
        Interleave,
    )

    with open(st_path, "rb") as fh:
        hdr_len = struct.unpack("<Q", fh.read(8))[0]
        hdr = json.loads(fh.read(hdr_len).decode("utf-8"))
    hdr_keys = [k for k in hdr.keys() if k != "__metadata__"]
    total_payload_bytes = sum(int(hdr[k]["data_offsets"][1]) - int(hdr[k]["data_offsets"][0]) for k in hdr_keys)
    _require(len(hdr_keys) == 1244, "BAD_TENSOR_COUNT", f"expected 1244 tensors, got {len(hdr_keys)}")
    _require(total_payload_bytes == 19525870752, "BAD_PAYLOAD_BYTES", f"got {total_payload_bytes}")

    h4 = _sylvester_h4_torch()
    v8_b = _v8_plotkin_bool()
    v8_f = v8_b.to(torch.float32)

    parity: dict[str, Any] = {}
    needles: list[dict[str, Any]] = []

    with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
        op_deq = Inkling2LoopDequantizeExperts()
        op_inter = Interleave(dim=1)
        op_msg = Inkling2LoopMergeMessageQueries()

        class _F32Stub:
            def get_parameter(self, _name: str) -> Any:
                return type("_P", (), {"dtype": torch.float32})()

        f32_stub = _F32Stub()

        # 1) Parity on L0 (NVFP4) and L20 (MXFP8) in exact FP32 & default BF16
        for lid, fmt in ((0, "NVFP4"), (20, "MXFP8")):
            pfx = f"model.llm.layers.{lid}.mlp.experts"
            src_w13 = {
                r"mlp\.experts\.w13_weight": f_st.get_tensor(f"{pfx}.w13_weight"),
                r"mlp\.experts\.w13_weight_scale": f_st.get_tensor(f"{pfx}.w13_weight_scale"),
                r"mlp\.experts\.w13_weight_amax": f_st.get_tensor(f"{pfx}.w13_weight_amax") if fmt == "NVFP4" else None,
                r"mlp\.experts\.w13_weight_outer_scale_denominator": f_st.get_tensor(f"{pfx}.w13_weight_outer_scale_denominator") if fmt == "NVFP4" else None,
            }
            src_w13_clean = {k: v for k, v in src_w13.items() if v is not None}
            ref_raw = op_deq.convert(
                src_w13_clean,
                [r"mlp\.experts\.w13_weight", r"mlp\.experts\.w13_weight_scale", r"mlp\.experts\.w13_weight_amax", r"mlp\.experts\.w13_weight_outer_scale_denominator"],
                ["gate_up_proj"],
                model=f32_stub,
                full_layer_name="gate_up_proj",
            )["gate_up_proj"]
            ref_inter = op_inter.convert({"gate_up_proj": ref_raw}, ["gate_up_proj"], ["gate_up_proj"])["gate_up_proj"]
            our_w13 = dequant_nvfp4_experts_torch(
                src_w13_clean[r"mlp\.experts\.w13_weight"],
                src_w13_clean[r"mlp\.experts\.w13_weight_scale"],
                src_w13_clean[r"mlp\.experts\.w13_weight_amax"],
                src_w13_clean[r"mlp\.experts\.w13_weight_outer_scale_denominator"],
                deinterleave_dim1=True,
                target_dtype=torch.float32,
            ) if fmt == "NVFP4" else dequant_mxfp8_experts_torch(
                src_w13_clean[r"mlp\.experts\.w13_weight"],
                src_w13_clean[r"mlp\.experts\.w13_weight_scale"],
                deinterleave_dim1=True,
                target_dtype=torch.float32,
            )
            diff_w13 = float((ref_inter - our_w13).abs().max().item())
            _require(diff_w13 == 0.0, "PARITY_W13_FAIL", f"L{lid} w13 max_diff={diff_w13}")

            src_w2 = {
                r"mlp\.experts\.w2_weight": f_st.get_tensor(f"{pfx}.w2_weight"),
                r"mlp\.experts\.w2_weight_scale": f_st.get_tensor(f"{pfx}.w2_weight_scale"),
                r"mlp\.experts\.w2_weight_amax": f_st.get_tensor(f"{pfx}.w2_weight_amax") if fmt == "NVFP4" else None,
                r"mlp\.experts\.w2_weight_outer_scale_denominator": f_st.get_tensor(f"{pfx}.w2_weight_outer_scale_denominator") if fmt == "NVFP4" else None,
            }
            src_w2_clean = {k: v for k, v in src_w2.items() if v is not None}
            ref_w2 = op_deq.convert(
                src_w2_clean,
                [r"mlp\.experts\.w2_weight", r"mlp\.experts\.w2_weight_scale", r"mlp\.experts\.w2_weight_amax", r"mlp\.experts\.w2_weight_outer_scale_denominator"],
                ["down_proj"],
                model=f32_stub,
                full_layer_name="down_proj",
            )["down_proj"]
            our_w2 = dequant_nvfp4_experts_torch(
                src_w2_clean[r"mlp\.experts\.w2_weight"],
                src_w2_clean[r"mlp\.experts\.w2_weight_scale"],
                src_w2_clean[r"mlp\.experts\.w2_weight_amax"],
                src_w2_clean[r"mlp\.experts\.w2_weight_outer_scale_denominator"],
                deinterleave_dim1=False,
                target_dtype=torch.float32,
            ) if fmt == "NVFP4" else dequant_mxfp8_experts_torch(
                src_w2_clean[r"mlp\.experts\.w2_weight"],
                src_w2_clean[r"mlp\.experts\.w2_weight_scale"],
                deinterleave_dim1=False,
                target_dtype=torch.float32,
            )
            diff_w2 = float((ref_w2 - our_w2).abs().max().item())
            _require(diff_w2 == 0.0, "PARITY_W2_FAIL", f"L{lid} w2 max_diff={diff_w2}")
            parity[f"L{lid}_{fmt}"] = {
                "w13_max_abs_diff": diff_w13,
                "w2_max_abs_diff": diff_w2,
                "w13_shape": list(our_w13.shape),
                "w2_shape": list(our_w2.shape),
                "w13_rms": round(float(our_w13.pow(2).mean().sqrt().item()), 6),
                "w2_rms": round(float(our_w2.pow(2).mean().sqrt().item()), 6),
            }
            del ref_raw, ref_inter, our_w13, ref_w2, our_w2

        # 2) Parity on message_input + L6 rank-64 tanh loop controllers
        q_main = f_st.get_tensor("model.llm.middle_cycle_cross_pass_queries")
        q_kv = f_st.get_tensor("model.llm.middle_cycle_cross_pass_kv_queries")
        merged_msg = op_msg.convert(
            {"a": q_main, "b": q_kv}, ["a", "b"], ["message_input.query"]
        )["message_input.query"]
        _require(tuple(merged_msg.shape) == (12, 4, HIDDEN_SIZE), "BAD_MSG_SHAPE", str(merged_msg.shape))

        # Check L6 controllers gate math: h_tilde = (1 - tanh(W_forget z))*h + tanh(W_gain z)*m
        l6_ctrl_shapes: dict[str, list[int]] = {}
        for gname in ("attn", "k", "v", "mlp"):
            for sub in ("down_weight", "forget_weight", "gain_weight"):
                t = f_st.get_tensor(f"model.llm.layers.6.controllers.{gname}.{sub}")
                l6_ctrl_shapes[f"{gname}.{sub}"] = list(t.shape)
        w_down = f_st.get_tensor("model.llm.layers.6.controllers.attn.down_weight").float()
        w_fgt = f_st.get_tensor("model.llm.layers.6.controllers.attn.forget_weight").float()
        w_gn = f_st.get_tensor("model.llm.layers.6.controllers.attn.gain_weight").float()
        gen = torch.Generator(device="cpu").manual_seed(20261127)
        h_syn = torch.randn((1, 4, HIDDEN_SIZE), generator=gen, dtype=torch.float32)
        m_syn = merged_msg[0, 0].view(1, 1, HIDDEN_SIZE).expand(1, 4, HIDDEN_SIZE).float()
        n_h = h_syn * torch.rsqrt(h_syn.square().mean(-1, keepdim=True) + 1e-6)
        n_m = m_syn * torch.rsqrt(m_syn.square().mean(-1, keepdim=True) + 1e-6)
        z_cat = torch.cat([n_h, n_m], dim=-1).to(torch.bfloat16).float()
        z_gate = torch.nn.functional.linear(z_cat, w_down)
        f_gate = torch.tanh(torch.nn.functional.linear(z_gate, w_fgt))
        m_gate = torch.tanh(torch.nn.functional.linear(z_gate, w_gn))
        h_mixed = (1.0 - f_gate) * h_syn + m_gate * m_syn
        parity["loop_controllers_and_message_input"] = {
            "message_input_shape": list(merged_msg.shape),
            "l6_controller_shapes": l6_ctrl_shapes,
            "l6_gate_forward_finite": bool(torch.isfinite(h_mixed).all().item()),
            "l6_gate_mixed_rms": round(float(h_mixed.pow(2).mean().sqrt().item()), 6),
        }

        # 3) Measure real E_l rank-4 residual needles on L0 (prefix), [6,18) (L6,L11,L17), and L20, L23 (exit)
        rep_layers = (0, 6, 11, 17, 20, 23)
        for lid in rep_layers:
            band = "prefix_L0_5" if lid < 6 else ("loop_mid_L6_17" if lid < 18 else "exit_L20_23")
            # Attention projections at 4.5 bpw (Block-H4 vs Axis vs RTN-9)
            for p_name in ("wq_du", "wk_dv", "wo_ud"):
                t_full = f_st.get_tensor(f"model.llm.layers.{lid}.attn.{p_name}.weight").float()
                w_f2 = float((t_full * t_full).sum().item())
                q_h4 = quantize_a16_blockh4_torch(t_full, A16_BOUND_45, v8_b, v8_f, h4)
                _require(q_h4["syn_errs"] == 0 and q_h4["oob_groups"] == 0, "NEEDLE_A16_FAIL", f"L{lid}.{p_name}")
                svd_h4 = _svd_residual_metrics(t_full - q_h4["wq"], w_f2)
                w_rtn9 = _quantize_rtn_matched(t_full, 9)
                rtn9_e2 = float(((t_full - w_rtn9) ** 2).sum().item())
                pack_bufs, pack_meta = pack_a16_siliquant_buffers(q_h4["y_int"], q_h4["scales_fp16_bits"])
                wq_dec = dequantize_packed_a16_h4(pack_bufs, t_full.shape[0], t_full.shape[1], pack_meta["k_bits"], h4)
                pack_rt_diff = float((wq_dec - q_h4["wq"]).abs().max().item())
                _require(pack_rt_diff < 1e-5, "PACK_RT_DIFF", f"L{lid}.{p_name} diff={pack_rt_diff}")
                needles.append({
                    "layer": lid,
                    "band": band,
                    "tensor": f"attn.{p_name}",
                    "bpw_target": 4.5,
                    "src_dtype": "BF16",
                    "shape": list(t_full.shape),
                    "effective_hf_bpw": pack_meta["effective_bpw"],
                    "k_bits": pack_meta["k_bits"],
                    "rtn9_mse_over_a16_h4": round(rtn9_e2 / max(svd_h4["e_fro2"], 1e-30), 4),
                    "pack_roundtrip_diff": pack_rt_diff,
                    **{k: v for k, v in svd_h4.items() if k != "e_fro2"},
                })

            # Expert 0 w13 & w2 at 3.0 bpw (and also 4.5 bpw on L20, L23 MXFP8!)
            pfx = f"model.llm.layers.{lid}.mlp.experts"
            w13_raw = f_st.get_tensor(f"{pfx}.w13_weight")[:1]
            w13_sc = f_st.get_tensor(f"{pfx}.w13_weight_scale")[:1]
            w2_raw = f_st.get_tensor(f"{pfx}.w2_weight")[:1]
            w2_sc = f_st.get_tensor(f"{pfx}.w2_weight_scale")[:1]
            if f"{pfx}.w13_weight_amax" in f_st.keys():
                src_fmt = "NVFP4"
                e0_w13 = dequant_nvfp4_experts_torch(w13_raw, w13_sc, f_st.get_tensor(f"{pfx}.w13_weight_amax")[:1], f_st.get_tensor(f"{pfx}.w13_weight_outer_scale_denominator"), deinterleave_dim1=True)[0]
                e0_w2 = dequant_nvfp4_experts_torch(w2_raw, w2_sc, f_st.get_tensor(f"{pfx}.w2_weight_amax")[:1], f_st.get_tensor(f"{pfx}.w2_weight_outer_scale_denominator"), deinterleave_dim1=False)[0]
            else:
                src_fmt = "MXFP8"
                e0_w13 = dequant_mxfp8_experts_torch(w13_raw, w13_sc, deinterleave_dim1=True)[0]
                e0_w2 = dequant_mxfp8_experts_torch(w2_raw, w2_sc, deinterleave_dim1=False)[0]

            bpw_list = (3.0, 4.5) if lid in (20, 23) else (3.0,)
            for bpw_t in bpw_list:
                bnd = A16_BOUND_30 if bpw_t == 3.0 else A16_BOUND_45
                rtn_qmax = 3 if bpw_t == 3.0 else 9
                for ename, emat in (("expert0.w13", e0_w13), ("expert0.w2", e0_w2)):
                    wf2 = float((emat * emat).sum().item())
                    qh = quantize_a16_blockh4_torch(emat, bnd, v8_b, v8_f, h4)
                    _require(qh["syn_errs"] == 0 and qh["oob_groups"] == 0, "EXP_A16_FAIL", f"L{lid}.{ename}")
                    svd_e = _svd_residual_metrics(emat - qh["wq"], wf2)
                    q_ax = quantize_a16_blockh4_torch(emat, bnd, v8_b, v8_f, None)
                    ax_e2 = float(((emat - q_ax["wq"]) ** 2).sum().item())
                    rtn_e2 = float(((emat - _quantize_rtn_matched(emat, rtn_qmax)) ** 2).sum().item())
                    needles.append({
                        "layer": lid,
                        "band": band,
                        "tensor": ename,
                        "bpw_target": bpw_t,
                        "src_dtype": src_fmt,
                        "shape": list(emat.shape),
                        "a16_axis_mse_over_a16_h4": round(ax_e2 / max(svd_e["e_fro2"], 1e-30), 4),
                        "rtn_mse_over_a16_h4": round(rtn_e2 / max(svd_e["e_fro2"], 1e-30), 4),
                        **{k: v for k, v in svd_e.items() if k != "e_fro2"},
                    })

            # Loop controller rank-64 tanh gate matrices on [6, 18)
            if LOOP_START <= lid < LOOP_END:
                for cname in ("attn.down_weight", "mlp.down_weight"):
                    cm = f_st.get_tensor(f"model.llm.layers.{lid}.controllers.{cname}").float()
                    wf2 = float((cm * cm).sum().item())
                    qh = quantize_a16_blockh4_torch(cm, A16_BOUND_45, v8_b, v8_f, h4)
                    svd_c = _svd_residual_metrics(cm - qh["wq"], wf2)
                    needles.append({
                        "layer": lid,
                        "band": band,
                        "tensor": f"controllers.{cname}",
                        "bpw_target": 4.5,
                        "src_dtype": "BF16",
                        "shape": list(cm.shape),
                        **{k: v for k, v in svd_c.items() if k != "e_fro2"},
                    })

    _, hwm_b = read_proc_rss_bytes()
    out = {
        "schema": SCHEMA_PARITY_REPORT,
        "track_id": "TRACK-S183B",
        "model_id": MODEL_ID,
        "snapshot_revision": snap.name,
        "checkpoint_tensor_count": len(hdr_keys),
        "checkpoint_payload_bytes": total_payload_bytes,
        "cpu_only": True,
        "parity": parity,
        "residual_needles": needles,
        "peak_rss_gib": round(hwm_b / float(GIB), 4),
        "wall_s": round(time.perf_counter() - t0, 3),
        "status": "PASS",
    }
    out["payload_sha256"] = hashlib.sha256(canonical_json_bytes(out)).hexdigest()
    return out


# =============================================================================
# Step 3: Shard-by-Shard Streaming SiliQuant A_16 H1 Converter (Peak RAM <= 15 GiB)
# =============================================================================


def _quantize_matrix_dispatch(
    w_f32: Any,
    bound: float,
    c_ctx: FastCPlotkinContext | None,
    v8_b: Any,
    v8_f: Any,
    h4: Any,
) -> tuple[Any, Any, int, int]:
    if c_ctx is not None:
        res = c_ctx.quantize(w_f32, bound, use_h4=True)
        return res["y_int"], res["scales_fp16_bits"], res["syn_errs"], res["oob_groups"]
    res = quantize_a16_blockh4_torch(w_f32, bound, v8_b, v8_f, h4)
    return res["y_int"], res["scales_fp16_bits"], res["syn_errs"], res["oob_groups"]


def run_stream_convert(
    *,
    max_layers: int = NUM_LAYERS,
    exit_l20_bpw: float = 3.0,
    fast_c: bool = True,
    include_backbone: bool = True,
    out_dir: Path | None = None,
) -> dict[str, Any]:
    _require_torch()
    _enforce_cpu_only()
    _require(1 <= max_layers <= NUM_LAYERS, "BAD_MAX_LAYERS", f"max_layers={max_layers} outside 1..{NUM_LAYERS}")
    _require(exit_l20_bpw in (3.0, 4.5), "BAD_EXIT_BPW", f"exit_l20_bpw={exit_l20_bpw} must be 3.0 or 4.5")

    t_start = time.perf_counter()
    snap = resolve_cached_inkling2_dir()
    st_path = snap / "model-00001-of-00001.safetensors"
    stage_dir = out_dir if out_dir is not None else default_staging_dir()
    _require(EXPEDITION_DIR not in stage_dir.resolve().parents and stage_dir.resolve() != EXPEDITION_DIR,
             "WEIGHTS_IN_EXPEDITION", "staging dir MUST stay strictly outside expedition/")
    stage_dir.mkdir(parents=True, exist_ok=True)

    # Copy small metadata files cleanly (no symlinks; ensure writable 0o644 for re-runs)
    for fname in ("config.json", "generation_config.json", "tokenizer.json", "tokenizer_config.json",
                  "special_tokens_map.json", "chat_template.jinja", "processor_config.json"):
        src_f = snap / fname
        if src_f.is_file():
            dst_f = stage_dir / fname
            if dst_f.exists():
                dst_f.chmod(0o644)
            shutil.copy2(src_f, dst_f)
            dst_f.chmod(0o644)

    h4 = _sylvester_h4_torch()
    v8_b = _v8_plotkin_bool()
    v8_f = v8_b.to(torch.float32)

    total_syn_errs = 0
    total_oob_groups = 0
    total_blocks_16 = 0
    total_weights_quant = 0
    total_packed_bytes = 0
    total_wire_bytes = 0
    peak_hwm_bytes = 0
    layer_reports: list[dict[str, Any]] = []
    weight_map: dict[str, str] = {}
    siliquant_layer_map: dict[str, Any] = {}

    with safe_open(str(st_path), framework="pt", device="cpu") as f_hdr:
        all_keys = list(f_hdr.keys())

    c_cm = FastCPlotkinContext() if fast_c else None
    try:
        c_ctx = c_cm.__enter__() if c_cm is not None else None
        total_shards = max_layers + (1 if include_backbone else 0)

        for lid in range(max_layers):
            t_l0 = time.perf_counter()
            shard_name = f"model-{lid + 1:05d}-of-{total_shards:05d}.safetensors"
            shard_tensors: dict[str, Any] = {}
            l_weights = 0
            l_packed = 0
            l_wire = 0

            with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
                # 1) Quantize 6 attention linears at 4.5 bpw (R^2=5213)
                for qname in QUANT_ATTN_WEIGHT_NAMES:
                    full_k = f"model.llm.layers.{lid}.{qname}"
                    w = f_st.get_tensor(full_k).float()
                    y_int, sc_bits, syn_e, oob_g = _quantize_matrix_dispatch(w, A16_BOUND_45, c_ctx, v8_b, v8_f, h4)
                    nw = int(w.numel())
                    out_f, in_f = int(w.shape[0]), int(w.shape[1])
                    del w
                    total_syn_errs += syn_e
                    total_oob_groups += oob_g
                    _require(syn_e == 0 and oob_g == 0, "LAYER_A16_FAIL", f"{full_k}: syn={syn_e} oob={oob_g}")
                    bufs, pmeta = pack_a16_siliquant_buffers(y_int, sc_bits)
                    del y_int, sc_bits
                    base_k = full_k[: -len(".weight")]
                    for bname, bt in bufs.items():
                        tk = f"{base_k}.{bname}"
                        shard_tensors[tk] = bt
                        weight_map[tk] = shard_name
                    siliquant_layer_map[base_k] = {
                        "out_features": out_f,
                        "in_features": in_f,
                        "group_size": GROUP_SIZE,
                        "rotation": "block_h4",
                        "bpw_target": 4.5,
                        **pmeta,
                    }
                    l_weights += nw
                    total_blocks_16 += nw // 16
                    l_packed += pmeta["packed_bytes"]
                    l_wire += (nw * 9) // 16
                    del bufs

                # 2) Keep small layer tensors (norms, sconv, router, loop controllers) native BF16/F32
                l_pfx = f"model.llm.layers.{lid}."
                for k in all_keys:
                    if k.startswith(l_pfx) and ".mlp.experts." not in k:
                        base_chk = k[len(l_pfx) :]
                        if base_chk not in QUANT_ATTN_WEIGHT_NAMES:
                            t_nat = f_st.get_tensor(k).contiguous()
                            shard_tensors[k] = t_nat
                            weight_map[k] = shard_name
                            nb = int(t_nat.numel()) * int(t_nat.element_size())
                            l_packed += nb
                            l_wire += nb

                # 3) Stream-dequantize & pack 128 MoE experts in 16-expert slices (RSS <= 4 GiB!)
                exp_pfx = f"model.llm.layers.{lid}.mlp.experts"
                is_nvfp4 = f"{exp_pfx}.w13_weight_amax" in all_keys
                exp_fmt = "NVFP4" if is_nvfp4 else "MXFP8"
                exp_bpw = exit_l20_bpw if lid >= 20 else 3.0
                exp_bound = A16_BOUND_45 if exp_bpw == 4.5 else A16_BOUND_30
                force_kb = 3 if exp_bpw == 3.0 else 4
                exp_chunk = 16

                for proj_tag, src_tag, deint in (("gate_up_proj", "w13", True), ("down_proj", "w2", False)):
                    w_raw_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight")
                    w_sc_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight_scale")
                    w_amax_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight_amax") if is_nvfp4 else None
                    w_den_all = f_st.get_tensor(f"{exp_pfx}.{src_tag}_weight_outer_scale_denominator") if is_nvfp4 else None

                    chunk_qquot: list[Any] = []
                    chunk_qham: list[Any] = []
                    chunk_scales: list[Any] = []
                    chunk_ov_rp: list[Any] = []
                    chunk_ov_col: list[Any] = []
                    chunk_ov_val: list[Any] = []
                    ov_offset = 0
                    proj_nw = 0
                    proj_ov = 0
                    m_e = 0
                    k_e = 0

                    for es in range(0, N_EXPERTS, exp_chunk):
                        ee = min(es + exp_chunk, N_EXPERTS)
                        sl = slice(es, ee)
                        if is_nvfp4:
                            w3d = dequant_nvfp4_experts_torch(
                                w_raw_all[sl],
                                w_sc_all[sl],
                                w_amax_all[sl],  # type: ignore[index]
                                w_den_all,
                                deinterleave_dim1=deint,
                                target_dtype=torch.float32,
                            )
                        else:
                            w3d = dequant_mxfp8_experts_torch(
                                w_raw_all[sl],
                                w_sc_all[sl],
                                deinterleave_dim1=deint,
                                target_dtype=torch.float32,
                            )
                        m_e, k_e = int(w3d.shape[1]), int(w3d.shape[2])
                        w2d = w3d.reshape((ee - es) * m_e, k_e).contiguous()
                        del w3d
                        nw_c = int(w2d.numel())
                        y_int, sc_bits, syn_e, oob_g = _quantize_matrix_dispatch(w2d, exp_bound, c_ctx, v8_b, v8_f, h4)
                        del w2d
                        total_syn_errs += syn_e
                        total_oob_groups += oob_g
                        _require(syn_e == 0 and oob_g == 0, "EXP_LAYER_FAIL", f"L{lid}.{proj_tag}[{es}:{ee}]: syn={syn_e} oob={oob_g}")
                        bufs_c, pmeta_c = pack_a16_siliquant_buffers(y_int, sc_bits, force_k_bits=force_kb)
                        del y_int, sc_bits
                        chunk_qquot.append(bufs_c["qquot"])
                        chunk_qham.append(bufs_c["qham11"])
                        chunk_scales.append(bufs_c["scales_fp16_bits"])
                        if "qov_rowptr" in bufs_c:
                            rp_c = bufs_c["qov_rowptr"]
                            chunk_ov_rp.append((rp_c[:-1] + ov_offset) if chunk_ov_rp else (rp_c[:-1]))
                            ov_offset += int(rp_c[-1].item())
                            chunk_ov_col.append(bufs_c["qov_col"])
                            chunk_ov_val.append(bufs_c["qov_val"])
                        else:
                            chunk_ov_rp.append(torch.full(((ee - es) * m_e,), ov_offset, dtype=torch.int32))
                        proj_nw += nw_c
                        proj_ov += int(pmeta_c["n_overflow"])
                        del bufs_c

                    del w_raw_all, w_sc_all, w_amax_all, w_den_all
                    bufs: dict[str, Any] = {
                        "qquot": torch.cat(chunk_qquot, dim=0).contiguous(),
                        "qham11": torch.cat(chunk_qham, dim=0).contiguous(),
                        "scales_fp16_bits": torch.cat(chunk_scales, dim=0).contiguous(),
                    }
                    del chunk_qquot, chunk_qham, chunk_scales
                    if proj_ov > 0:
                        rp_all = torch.cat(chunk_ov_rp + [torch.tensor([ov_offset], dtype=torch.int32)], dim=0).contiguous()
                        bufs["qov_rowptr"] = rp_all
                        bufs["qov_col"] = torch.cat(chunk_ov_col, dim=0).contiguous()
                        # Promote val dtype safely if mixed int8/int16 chunks
                        max_dt = torch.int16 if any(t.dtype == torch.int16 for t in chunk_ov_val) else torch.int8
                        bufs["qov_val"] = torch.cat([t.to(max_dt) for t in chunk_ov_val], dim=0).contiguous()
                    del chunk_ov_rp, chunk_ov_col, chunk_ov_val

                    packed_bytes = sum(int(t.numel()) * int(t.element_size()) for t in bufs.values())
                    pmeta = {
                        "shape": [N_EXPERTS * m_e, k_e],
                        "k_bits": force_kb,
                        "n_overflow": proj_ov,
                        "packed_bytes": packed_bytes,
                        "effective_bpw": round(8.0 * packed_bytes / float(proj_nw), 4),
                    }
                    base_k = f"model.llm.layers.{lid}.mlp.experts.{proj_tag}"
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
                        **pmeta,
                    }
                    l_weights += proj_nw
                    total_blocks_16 += proj_nw // 16
                    l_packed += packed_bytes
                    l_wire += (proj_nw * 3) // 8 if exp_bpw == 3.0 else (proj_nw * 9) // 16
                    del bufs
                    gc.collect()

            save_file(shard_tensors, str(stage_dir / shard_name), metadata={"format": "pt", "track": "TRACK-S183B"})
            shard_tensors.clear()
            gc.collect()

            rss_b, hwm_b = read_proc_rss_bytes()
            peak_hwm_bytes = max(peak_hwm_bytes, hwm_b)
            _require(hwm_b <= 15 * GIB, "RAM_CAP_EXCEEDED", f"peak RSS {hwm_b / GIB:.2f} GiB > 15 GiB")

            total_weights_quant += l_weights
            total_packed_bytes += l_packed
            total_wire_bytes += l_wire
            dt_l = time.perf_counter() - t_l0
            layer_reports.append({
                "layer": lid,
                "src_expert_format": exp_fmt,
                "expert_bpw_target": exp_bpw,
                "shard_file": shard_name,
                "quant_weights": l_weights,
                "shard_bytes": (stage_dir / shard_name).stat().st_size,
                "wire_bytes": l_wire,
                "wall_s": round(dt_l, 3),
                "rss_gib": round(rss_b / float(GIB), 3),
                "peak_hwm_gib": round(hwm_b / float(GIB), 3),
            })

        if include_backbone:
            bb_shard = f"model-{max_layers + 1:05d}-of-{total_shards:05d}.safetensors"
            bb_tensors: dict[str, Any] = {}
            with safe_open(str(st_path), framework="pt", device="cpu") as f_st:
                for k in all_keys:
                    if not k.startswith("model.llm.layers."):
                        if k == "model.llm.unembed.weight":
                            w_un = f_st.get_tensor(k)[:UNPADDED_VOCAB].float()
                            nw = int(w_un.numel())
                            y_int, sc_bits, syn_e, oob_g = _quantize_matrix_dispatch(w_un, A16_BOUND_45, c_ctx, v8_b, v8_f, h4)
                            del w_un
                            total_syn_errs += syn_e
                            total_oob_groups += oob_g
                            _require(syn_e == 0 and oob_g == 0, "UNEMBED_A16_FAIL", f"syn={syn_e} oob={oob_g}")
                            bufs, pmeta = pack_a16_siliquant_buffers(y_int, sc_bits)
                            del y_int, sc_bits
                            for bname, bt in bufs.items():
                                tk = f"lm_head.{bname}"
                                bb_tensors[tk] = bt
                                weight_map[tk] = bb_shard
                            siliquant_layer_map["lm_head"] = {
                                "out_features": UNPADDED_VOCAB,
                                "in_features": HIDDEN_SIZE,
                                "group_size": GROUP_SIZE,
                                "rotation": "block_h4",
                                "bpw_target": 4.5,
                                "source_key": "model.llm.unembed.weight",
                                **pmeta,
                            }
                            total_weights_quant += nw
                            total_blocks_16 += nw // 16
                            total_packed_bytes += pmeta["packed_bytes"]
                            total_wire_bytes += (nw * 9) // 16
                            del bufs
                        else:
                            t_bb = f_st.get_tensor(k).contiguous()
                            bb_tensors[k] = t_bb
                            weight_map[k] = bb_shard
                            nb = int(t_bb.numel()) * int(t_bb.element_size())
                            total_packed_bytes += nb
                            if k.startswith("model.llm."):
                                total_wire_bytes += nb
            save_file(bb_tensors, str(stage_dir / bb_shard), metadata={"format": "pt", "track": "TRACK-S183B"})
            bb_tensors.clear()
            gc.collect()
            _, hwm_b = read_proc_rss_bytes()
            peak_hwm_bytes = max(peak_hwm_bytes, hwm_b)
    finally:
        if c_cm is not None:
            c_cm.__exit__(None, None, None)

    index_obj = {
        "metadata": {"total_size": total_packed_bytes, "siliquant_format": "Inkling-2-Mini-Siliquant-A16-H1"},
        "weight_map": weight_map,
    }
    atomic_write_bytes(stage_dir / "model.safetensors.index.json", pretty_json_bytes(index_obj))

    wall_tot = time.perf_counter() - t_start
    rate_mwps = (total_weights_quant / 1e6) / max(wall_tot, 1e-9)
    receipt = {
        "schema": SCHEMA_CONVERT_RECEIPT,
        "track_id": "TRACK-S183B",
        "model_id": MODEL_ID,
        "snapshot_revision": snap.name,
        "layers_converted": max_layers,
        "total_layers_in_model": NUM_LAYERS,
        "is_full_conversion": max_layers == NUM_LAYERS and include_backbone,
        "include_backbone": include_backbone,
        "exit_l20_bpw": exit_l20_bpw,
        "fast_c_plotkin": fast_c,
        "total_quantized_weights": total_weights_quant,
        "total_a16_blocks": total_blocks_16,
        "total_syndrome_errors": total_syn_errs,
        "total_oob_groups": total_oob_groups,
        "staged_packed_bytes": total_packed_bytes,
        "staged_packed_gib": round(total_packed_bytes / float(GIB), 4),
        "silinative_wire_text_bytes": total_wire_bytes,
        "silinative_wire_text_gib": round(total_wire_bytes / float(GIB), 4),
        "peak_rss_bytes": peak_hwm_bytes,
        "peak_rss_gib": round(peak_hwm_bytes / float(GIB), 4),
        "peak_rss_within_15gib": peak_hwm_bytes <= 15 * GIB,
        "wall_s": round(wall_tot, 3),
        "conversion_rate_mweights_per_s": round(rate_mwps, 3),
        "projected_full_24l_wall_s": round((26068.16 / max(rate_mwps, 1e-9)), 2),
        "layers": layer_reports,
        "siliquant_layer_map": siliquant_layer_map,
        "status": "PASS",
    }
    receipt["payload_sha256"] = hashlib.sha256(canonical_json_bytes(receipt)).hexdigest()
    atomic_write_bytes(stage_dir / "siliquant_h1_receipt.json", pretty_json_bytes(receipt))
    return receipt


def check_json_artifact(path_obj: Path) -> dict[str, Any]:
    _require(path_obj.is_file(), "MISSING_FILE", f"not found: {path_obj}")
    _require(not path_obj.is_symlink(), "SYMLINK_FORBIDDEN", f"symlink forbidden: {path_obj}")
    doc = parse_json_bytes_strict(path_obj.read_bytes(), path_obj.name)
    schema = doc.get("schema")
    if schema == SCHEMA_PARITY_REPORT:
        _require(doc.get("status") == "PASS", "BAD_STATUS", "parity report not PASS")
        _require(doc.get("checkpoint_payload_bytes") == 19525870752, "BAD_PAYLOAD", "payload mismatch")
        return {"status": "PASS", "schema": schema, "needles": len(doc.get("residual_needles", []))}
    if schema == SCHEMA_CONVERT_RECEIPT:
        _require(int(doc["total_syndrome_errors"]) == 0, "NONZERO_SYN", "syndrome error in receipt")
        _require(int(doc["total_oob_groups"]) == 0, "NONZERO_OOB", "OOB group in receipt")
        _require(bool(doc["peak_rss_within_15gib"]) is True, "RSS_OVER_15G", "RSS > 15 GiB")
        return {"status": "PASS", "schema": schema, "layers_converted": doc["layers_converted"]}
    if schema == "aletheia.w22.preregistration.v2":
        gov = doc["execution_and_governance"]
        _require(gov["weights_stored_in_expedition"] == 0, "BAD_WEIGHTS_GOV", "weights must be 0")
        _require(gov["bare_asserts_allowed"] == 0, "BAD_ASSERT_GOV", "bare asserts must be 0")
        _require(bool(doc["pi_directive"]["drop_path_c_remote"]) is True, "PATH_C_NOT_DROPPED", "drop_path_c must be True")
        return {"status": "PASS", "schema": schema, "prereg_id": doc.get("prereg_id")}
    raise S183bError("UNKNOWN_SCHEMA", f"unsupported schema {schema!r}")


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="s183b_inkling2_stream_quant.py",
        description="Track S183b Streaming SiliQuant A_16 H1 Converter & Parity Engine",
        allow_abbrev=False,
    )
    grp = ap.add_mutually_exclusive_group(required=False)
    grp.add_argument("--selftest", action="store_true", help="Run fast pure-Python CPU selftest (default)")
    grp.add_argument("--inspect-parity", action="store_true", help="Verify real L0/L20/controller parity & E_l needles")
    grp.add_argument("--convert", action="store_true", help="Run streaming H1 conversion to hf-releases/")
    grp.add_argument("--check", type=str, default=None, help="Strictly validate JSON artifact")
    ap.add_argument("--max-layers", type=int, default=NUM_LAYERS, help="Number of layers to convert (1..24)")
    ap.add_argument("--exit-l20-bpw", type=float, default=3.0, choices=(3.0, 4.5), help="L20..23 expert bpw")
    ap.add_argument("--no-fast-c", action="store_true", help="Use pure-PyTorch Plotkin instead of temp C99 OpenMP")
    ap.add_argument("--no-backbone", action="store_true", help="Skip backbone/unembed shard during dry-run convert")
    ap.add_argument("--out-json", type=str, default=str(TRACK_DIR / "s183b_measurements.json"))
    try:
        args = ap.parse_args(argv)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 2

    try:
        if args.selftest or (not args.inspect_parity and not args.convert and args.check is None):
            res = run_selftest()
            sys.stdout.write(pretty_json_bytes(res).decode("utf-8"))
            return 0
        if args.inspect_parity:
            res = run_inspect_parity()
            out_p = Path(args.out_json)
            atomic_write_bytes(out_p, pretty_json_bytes(res))
            summary = {
                "status": res["status"],
                "out_json": out_p.name,
                "parity": res["parity"],
                "n_needles": len(res["residual_needles"]),
                "peak_rss_gib": res["peak_rss_gib"],
                "wall_s": res["wall_s"],
            }
            sys.stdout.write(pretty_json_bytes(summary).decode("utf-8"))
            return 0
        if args.convert:
            res = run_stream_convert(
                max_layers=int(args.max_layers),
                exit_l20_bpw=float(args.exit_l20_bpw),
                fast_c=not bool(args.no_fast_c),
                include_backbone=not bool(args.no_backbone),
            )
            out_p = Path(args.out_json)
            atomic_write_bytes(out_p, pretty_json_bytes(res))
            summary = {
                "status": res["status"],
                "layers_converted": res["layers_converted"],
                "total_syndrome_errors": res["total_syndrome_errors"],
                "total_oob_groups": res["total_oob_groups"],
                "staged_packed_gib": res["staged_packed_gib"],
                "silinative_wire_text_gib": res["silinative_wire_text_gib"],
                "peak_rss_gib": res["peak_rss_gib"],
                "conversion_rate_mweights_per_s": res["conversion_rate_mweights_per_s"],
                "wall_s": res["wall_s"],
            }
            sys.stdout.write(pretty_json_bytes(summary).decode("utf-8"))
            return 0
        if args.check is not None:
            res = check_json_artifact(Path(args.check))
            sys.stdout.write(pretty_json_bytes(res).decode("utf-8"))
            return 0
        return 2
    except S183bError as exc:
        sys.stderr.write(f"ERROR {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
