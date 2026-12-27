#!/usr/bin/env python3
"""Stage-3 FC-Static-Deep v3 Architecture, Kernel Plug-In Adapters, & Certified Hybrid Archive.

Built directly from Stage-2 RTX 3080 forensic findings (STAGE2_GPU_VERDICT.md &
SOP27_WHY_PEEL_DELTA35_STATIC_DISPATCH.md):
  - Keeps the Stage-2 silicon winner (`fc_static_deep`: 4L Conv4 + Householder-Delta
    (beta in (0,2)) + SwiGLU + 1 global attention layer @ L=3 -> 2.023x CUDA-Graph
    4K decode vs llama, #1 Same-Data, #1 4x OOD LM1024, 1.000 arith_binary@1024).
  - Kills falsified components: Dynamic Frame Compiler (falsified at R/C=4 & R/C=1),
    2nd global attention layer (-28.2% 4K decode), Step-0 init_log_temp=+2.5 freeze.
  - Adds Stage-3 exact-operator upgrades (ALL <=0.05% param parity around 962,944):
      1. Clean plug-in adapter for Astra's fused Triton Householder-Delta kernel
         (`../fused_householder_delta.py`) with mandatory Hopper `FLA_TILELANG=0` +
         `Triton>=3.7.1` guard and exact FP64/FP32 reference fallback on CPU.
      2. Warm initialization (`init_log_temp=0.0`, Step-0 norm_H ~ 0.90 >> 0.65) +
         delayed cosine entropy sharpening (`0 -> 0.005` after 70% of the wall slot).
      3. Single L=3 hybrid global attention (`2-ALiBi + 2-NoPE` heads + causal `Conv2`
         key-shift) + full ablation suite (`fc_v3_alibi_only`, `fc_v3_conv2k_only`,
         `fc_v3_nope_warm`) + `llama` & `qwen4_mini` baselines.
      4. Sound FP64 `ClusteredCertifiedArchiveV3` supporting exact ALiBi relative-bias
         upper bounds (`ub_dot - m_h*(t - j_max_c)`), standalone R2-4 verifier, AND
         clean plug-in hook for Astra's BF16 sparse-gather decode kernel
         (`../fused_sparse_gather_attn.py`).
  - Zero bare asserts (R4-safe under python -O), ZERO host syncs in decode paths.
"""

from __future__ import annotations

import importlib.util
import math
import os
import pathlib
import sys
from dataclasses import dataclass
from typing import Any, Callable

import torch
import torch.nn as nn
import torch.nn.functional as F

EPS64 = float(torch.finfo(torch.float64).eps)
U64 = 0.5 * EPS64
TINY64 = float(torch.finfo(torch.float64).tiny)
MAX64 = float(torch.finfo(torch.float64).max)
EPS32 = float(torch.finfo(torch.float32).eps)
U32 = 0.5 * EPS32
TINY32 = float(torch.finfo(torch.float32).tiny)
# R7 P0.2 + P1.3 + R8 P1.2: Exact 1-to-1 magnitude domain parity with fused_sparse_gather_attn.py (|q|, |k|, |v| <= 2^20)
MAX_CERTIFIED_Q_ABS = 1048576.0
MAX_CERTIFIED_K_ABS = 1048576.0
MAX_CERTIFIED_V_ABS = 1048576.0


def _logit_rounding_slack_upper(
    accum_dtype_str: str,
    q_norm_max: float,
    k_norm_max: float,
    bias_abs_max: float,
    dk: int,
    dv: int,
    n_tok: int,
    v_max: float,
) -> float:
    """Universal outward-rounded Higham dot+bias+softmax L2 error slack across ALL float dtypes (FP64/FP32/BF16/FP16)."""
    if not (
        math.isfinite(q_norm_max) and q_norm_max >= 0.0
        and math.isfinite(k_norm_max) and k_norm_max >= 0.0
        and math.isfinite(bias_abs_max) and bias_abs_max >= 0.0
        and math.isfinite(v_max) and v_max >= 0.0
    ):
        return float("nan")
    dt_map = {
        "float64": torch.float64,
        "float32": torch.float32,
        "bfloat16": torch.bfloat16,
        "float16": torch.float16,
    }
    acc_dt = dt_map.get(accum_dtype_str, torch.float32)
    fi = torch.finfo(acc_dt)
    u = 0.5 * float(fi.eps)
    tiny_u = float(fi.tiny)
    qk_up = math.nextafter(q_norm_max * k_norm_max, math.inf)
    s_max = math.nextafter(qk_up + bias_abs_max, math.inf)
    if not math.isfinite(s_max):
        return float("nan")
    denom_d = 1.0 - float(dk + 4) * u
    if denom_d <= 0.0:
        return float("nan")
    gam_d = (float(dk + 4) * u) / denom_d
    eta_logit = math.nextafter(gam_d * s_max + float(dk + 4) * tiny_u, math.inf)
    # Exact softmax L_inf -> L_1 TV bound: ||p_hat - p||_1 <= 2*tanh(eta/2) <= min(2.0, eta)
    l1_shift = 2.0 if (not math.isfinite(eta_logit) or eta_logit >= 2.0) else eta_logit
    red_slack = (16.0 * float(dv + max(1, n_tok)) * u) * v_max
    return math.nextafter(math.nextafter(v_max * l1_shift + red_slack, math.inf), math.inf)


def _fp32_logit_slack_upper(
    q_norm_max: float,
    k_norm_max: float,
    bias_abs_max: float,
    dk: int,
    dv: int,
    n_tok: int,
    v_max: float,
) -> float:
    return _logit_rounding_slack_upper("float32", q_norm_max, k_norm_max, bias_abs_max, dk, dv, n_tok, v_max)

STAGE3_ARMS = (
    "llama",
    "qwen4_mini",
    "fc_v3_nope_warm",
    "fc_v3_alibi_only",
    "fc_v3_conv2k_only",
    "fc_static_deep_v3_2",
)
STAGE3_CORE_ARMS = (
    "llama",
    "qwen4_mini",
    "fc_v3_nope_warm",
    "fc_static_deep_v3_2",
)


def require(cond: bool, msg: str) -> None:
    """R4-safe invariant check active even under python -O."""
    if not cond:
        raise RuntimeError(msg)


class _NoTF32:
    """Temporarily disable TF32 matmul on CUDA so FP32/FP64 verification stays exact."""

    def __enter__(self) -> None:
        self._prev = torch.backends.cuda.matmul.allow_tf32
        torch.backends.cuda.matmul.allow_tf32 = False

    def __exit__(self, exc_type, exc, tb) -> None:
        torch.backends.cuda.matmul.allow_tf32 = self._prev


# ---------------------------------------------------------------------------
# 0. Hopper Dory 2.0 Guard & Kernel Plug-In Registries (Astra Integration!)
# ---------------------------------------------------------------------------

_HD_KERNEL_OVERRIDE: Callable[..., Any] | None = None
_SPARSE_GATHER_OVERRIDE: Callable[..., Any] | None = None


def _parse_version_tuple(ver_str: str) -> tuple[int, ...]:
    nums: list[int] = []
    for part in ver_str.split("."):
        digits = ""
        for ch in part:
            if ch.isdigit():
                digits += ch
            else:
                break
        if digits:
            nums.append(int(digits))
        else:
            break
    return tuple(nums) if nums else (0,)


def check_hopper_triton_guard(
    compute_capability: tuple[int, int] | None = None,
    env: dict[str, str] | None = None,
    triton_version: str | None = None,
) -> tuple[bool, str]:
    """Dory 2.0 / Automodel#5448 guard: Hopper (sm_90+) MUST pin FLA_TILELANG=0 & Triton>=3.7.1."""
    cc = compute_capability
    if cc is None:
        if torch.cuda.is_available():
            cc = torch.cuda.get_device_capability()
        else:
            return True, "non-cuda/cpu: Hopper TileLang guard not applicable"
    if cc[0] < 9:
        return True, f"sm_{cc[0]}{cc[1]} (<sm_90): Hopper TileLang guard not triggered"
    env_map = os.environ if env is None else env
    if env_map.get("FLA_TILELANG") != "0":
        return False, f"Hopper sm_{cc[0]}{cc[1]} requires FLA_TILELANG=0 (got {env_map.get('FLA_TILELANG')!r})"
    tver = triton_version
    if tver is None:
        try:
            import triton  # type: ignore

            tver = getattr(triton, "__version__", "0.0.0")
        except Exception:
            return False, f"Hopper sm_{cc[0]}{cc[1]} requires Triton>=3.7.1, but triton is unavailable"
    if _parse_version_tuple(tver) < (3, 7, 1):
        return False, f"Hopper sm_{cc[0]}{cc[1]} requires Triton>=3.7.1 (got {tver})"
    return True, f"Hopper sm_{cc[0]}{cc[1]} guard OK (FLA_TILELANG=0, Triton={tver})"


def register_householder_delta_kernel(fn: Callable[..., Any] | None) -> None:
    """Register (or clear with None) a fused Householder-Delta kernel matching Stage-2/3 signature."""
    global _HD_KERNEL_OVERRIDE
    _HD_KERNEL_OVERRIDE = fn


def register_sparse_gather_kernel(fn: Callable[..., Any] | None) -> None:
    """Register (or clear with None) a fused BF16 sparse-gather attention decode kernel."""
    global _SPARSE_GATHER_OVERRIDE
    _SPARSE_GATHER_OVERRIDE = fn


_KERNEL_DIR = pathlib.Path(__file__).resolve().parent


def _try_load_sibling_kernel(filename: str, attr_candidates: tuple[str, ...]) -> Callable[..., Any] | None:
    """Load sibling Stage-3 v3.2 kernel module from the self-contained snapshot directory."""
    cand_path = _KERNEL_DIR / filename
    mod_name = f"_stage3_v32_ext_{cand_path.stem}"
    mod = sys.modules.get(mod_name)
    if mod is None:
        if not cand_path.is_file():
            return None
        spec = importlib.util.spec_from_file_location(mod_name, cand_path)
        if spec is None or spec.loader is None:
            return None
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
    for attr in attr_candidates:
        fn = getattr(mod, attr, None)
        if callable(fn):
            return fn
    return None


def delayed_cosine_ent_coef(
    progress: float,
    warmup_frac: float = 0.70,
    max_coef: float = 0.005,
) -> float:
    """Delayed cosine entropy-sharpening schedule: 0.0 for progress <= warmup_frac, smooth ramp to max_coef."""
    require(math.isfinite(progress) and 0.0 <= progress <= 1.0, f"Invalid progress: {progress}")
    require(0.70 <= warmup_frac < 1.0 and 0.0 <= max_coef <= 0.005, f"Invalid schedule params: {warmup_frac}, {max_coef}")
    if progress <= warmup_frac:
        return 0.0
    u = (progress - warmup_frac) / (1.0 - warmup_frac)
    return 0.5 * (1.0 - math.cos(math.pi * u)) * max_coef


# ---------------------------------------------------------------------------
# 1. Exact Shared Primitives (RMSNorm, RoPE, Exact Reference Householder-Delta)
# ---------------------------------------------------------------------------


class RMSNorm(nn.Module):
    def __init__(self, dim: int, eps: float = 1e-6):
        super().__init__()
        self.eps = eps
        self.weight = nn.Parameter(torch.ones(dim))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        work_dtype = torch.float64 if x.dtype == torch.float64 else torch.float32
        xf = x.to(work_dtype)
        y = xf * torch.rsqrt(xf.pow(2).mean(dim=-1, keepdim=True) + self.eps)
        return (y * self.weight.to(work_dtype)).to(x.dtype)


def l2norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
    return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps)


def build_rope_cache(
    seq_len: int,
    head_dim: int,
    base: float,
    device: torch.device,
    dtype: torch.dtype,
    offset: int = 0,
) -> tuple[torch.Tensor, torch.Tensor]:
    work_dtype = torch.float64 if dtype == torch.float64 else torch.float32
    inv_freq = 1.0 / (base ** (torch.arange(0, head_dim, 2, device=device, dtype=work_dtype) / head_dim))
    pos = torch.arange(offset, offset + seq_len, device=device, dtype=work_dtype)
    freqs = torch.outer(pos, inv_freq)
    emb = torch.cat((freqs, freqs), dim=-1)
    return emb.cos().to(dtype).unsqueeze(0), emb.sin().to(dtype).unsqueeze(0)


def apply_rope(q: torch.Tensor, k: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    def _rot(x: torch.Tensor) -> torch.Tensor:
        h = x.shape[-1] // 2
        return torch.cat((-x[..., h:], x[..., :h]), dim=-1)

    c = cos.unsqueeze(1)
    s = sin.unsqueeze(1)
    return (q * c) + (_rot(q) * s), (k * c) + (_rot(k) * s)


def chunk_gated_delta_rule_ref(
    query: torch.Tensor,
    key: torch.Tensor,
    value: torch.Tensor,
    g: torch.Tensor,
    beta: torch.Tensor,
    chunk_size: int = 32,
    initial_state: torch.Tensor | None = None,
    output_final_state: bool = False,
) -> tuple[torch.Tensor, torch.Tensor | None]:
    """Exact reference chunked WY Gated Delta / Householder-Delta (beta in (0, 2)), supporting GQA."""
    orig_dtype = query.dtype
    work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
    B_in, T_in, Hk, _ = query.shape
    Hv = value.shape[2]
    with torch.amp.autocast(device_type=query.device.type, enabled=False):
        if Hk != Hv:
            require(Hv % Hk == 0, f"Hv ({Hv}) must be a multiple of Hk ({Hk})")
            rep = Hv // Hk
            query = query.repeat_interleave(rep, dim=2)
            key = key.repeat_interleave(rep, dim=2)
        q = l2norm(query.to(work_dtype), dim=-1)
        k = l2norm(key.to(work_dtype), dim=-1)
        v = value.to(work_dtype)
        g_w = g.to(work_dtype)
        b_w = beta.to(work_dtype)

        q, k, v = [x.transpose(1, 2).contiguous() for x in (q, k, v)]
        b_w = b_w.transpose(1, 2).contiguous()
        g_w = g_w.transpose(1, 2).contiguous()

        B, H, T, dk = k.shape
        dv = v.shape[-1]
        pad = (chunk_size - T % chunk_size) % chunk_size
        if pad > 0:
            q = F.pad(q, (0, 0, 0, pad))
            k = F.pad(k, (0, 0, 0, pad))
            v = F.pad(v, (0, 0, 0, pad))
            b_w = F.pad(b_w, (0, pad))
            g_w = F.pad(g_w, (0, pad))
        T_pad = q.shape[2]
        nc = T_pad // chunk_size

        q = q * (dk ** -0.5)
        v_beta = v * b_w.unsqueeze(-1)
        k_beta = k * b_w.unsqueeze(-1)

        q, k, v_beta, k_beta = [x.reshape(B, H, nc, chunk_size, -1) for x in (q, k, v_beta, k_beta)]
        g_w = g_w.reshape(B, H, nc, chunk_size).cumsum(dim=-1)

        tri_strict = torch.triu(torch.ones(chunk_size, chunk_size, dtype=torch.bool, device=q.device), diagonal=0)
        tri_upper = torch.triu(torch.ones(chunk_size, chunk_size, dtype=torch.bool, device=q.device), diagonal=1)

        decay_diff = (g_w.unsqueeze(-1) - g_w.unsqueeze(-2)).clamp(max=0.0)
        decay_mask = torch.tril(decay_diff).exp().tril()

        strict_m = -(k_beta @ k.transpose(-1, -2)) * decay_mask
        strict_m = strict_m.masked_fill(tri_strict, 0.0)
        eye = torch.eye(chunk_size, dtype=work_dtype, device=q.device)
        rhs_u = v_beta
        rhs_w = k_beta * g_w.exp().unsqueeze(-1)
        mat_l = eye - strict_m
        u_all = torch.linalg.solve_triangular(mat_l, rhs_u, upper=False, unitriangular=True)
        w_all = torch.linalg.solve_triangular(mat_l, rhs_w, upper=False, unitriangular=True)

        state = (
            q.new_zeros(B, H, dk, dv, dtype=work_dtype)
            if initial_state is None
            else initial_state.to(work_dtype).clone()
        )
        out_chunks = []
        for i in range(nc):
            q_i, k_i = q[:, :, i], k[:, :, i]
            intra = (q_i @ k_i.transpose(-1, -2) * decay_mask[:, :, i]).masked_fill(tri_upper, 0.0)
            v_new = u_all[:, :, i] - (w_all[:, :, i] @ state)
            inter = (q_i * g_w[:, :, i].exp().unsqueeze(-1)) @ state
            out_chunks.append(inter + intra @ v_new)

            g_end = g_w[:, :, i, -1]
            state = state * g_end.exp().unsqueeze(-1).unsqueeze(-1)
            k_scaled = k_i * (g_end.unsqueeze(-1) - g_w[:, :, i]).exp().unsqueeze(-1)
            state = state + k_scaled.transpose(-1, -2) @ v_new

        out = torch.cat(out_chunks, dim=2)[:, :, :T, :].transpose(1, 2).contiguous()
        return out.to(orig_dtype), (state if output_final_state else None)


_LAST_HD_BACKEND_USED: str = "uninitialized"


def get_last_hd_backend_used() -> str:
    return _LAST_HD_BACKEND_USED


def _dispatch_sibling_hd_kernel(
    query: torch.Tensor,
    key: torch.Tensor,
    value: torch.Tensor,
    g: torch.Tensor,
    beta: torch.Tensor,
    *,
    chunk_size: int = 32,
    initial_state: torch.Tensor | None = None,
    output_final_state: bool = False,
    backend: str = "auto",
) -> tuple[torch.Tensor, torch.Tensor | None] | None:
    """Invoke sibling fused_householder_delta and fail-closed attest its post-execution backend."""
    global _LAST_HD_BACKEND_USED
    fn = _try_load_sibling_kernel(
        "fused_householder_delta.py",
        ("fused_householder_delta", "chunk_householder_delta_triton"),
    )
    if fn is None:
        return None
    out_hd = fn(
        query, key, value, g, beta, chunk_size=chunk_size,
        initial_state=initial_state, output_final_state=output_final_state,
    )
    # R5 P1.1 + v3.1 fix: Read actual executed backend via _try_load_sibling_kernel (same module, never stale sys.modules key!)
    get_hd_be = _try_load_sibling_kernel("fused_householder_delta.py", ("get_last_hd_backend",))
    actual_bk = str(get_hd_be()) if callable(get_hd_be) else "unknown"
    if actual_bk == "triton":
        _LAST_HD_BACKEND_USED = "triton_fused_hd"
    elif actual_bk == "triton_interpret":
        _LAST_HD_BACKEND_USED = "triton_interpret_hd"
    else:
        _LAST_HD_BACKEND_USED = "python_fallback"
    if backend == "triton":
        require(
            _LAST_HD_BACKEND_USED == "triton_fused_hd",
            f"backend='triton' requested, but fused_householder_delta executed '{actual_bk}' (no silent fallback)",
        )
    return out_hd


def chunk_householder_delta(
    query: torch.Tensor,
    key: torch.Tensor,
    value: torch.Tensor,
    g: torch.Tensor,
    beta: torch.Tensor,
    chunk_size: int = 32,
    initial_state: torch.Tensor | None = None,
    output_final_state: bool = False,
    backend: str = "ref",
) -> tuple[torch.Tensor, torch.Tensor | None]:
    """Unified Stage-3 Householder-Delta dispatcher (enforces C<=32, FP32/FP64 IEEE, fail-closed triton)."""
    global _LAST_HD_BACKEND_USED
    require(1 <= int(chunk_size) <= 32, f"WY Householder-Delta requires 1 <= chunk_size <= 32 (got {chunk_size}; cond(ut)=Theta(C^2))")
    require(backend in ("ref", "auto", "triton"), f"Unknown HD backend: {backend}")

    if backend == "ref":
        _LAST_HD_BACKEND_USED = "python_ref"
        return chunk_gated_delta_rule_ref(
            query, key, value, g, beta,
            chunk_size=chunk_size, initial_state=initial_state, output_final_state=output_final_state,
        )

    if _HD_KERNEL_OVERRIDE is not None:
        _LAST_HD_BACKEND_USED = "triton_override"
        return _HD_KERNEL_OVERRIDE(
            query, key, value, g, beta, chunk_size=chunk_size,
            initial_state=initial_state, output_final_state=output_final_state,
        )

    if query.dtype == torch.float64:
        require(backend != "triton", "backend='triton' forbids silent fallback to FP64 reference")
        _LAST_HD_BACKEND_USED = "python_ref_fp64"
        return chunk_gated_delta_rule_ref(
            query, key, value, g, beta,
            chunk_size=chunk_size, initial_state=initial_state, output_final_state=output_final_state,
        )

    if query.device.type != "cuda":
        require(backend != "triton", "backend='triton' requested on non-CUDA device without override (no silent fallback)")
        _LAST_HD_BACKEND_USED = "python_ref"
        return chunk_gated_delta_rule_ref(
            query, key, value, g, beta,
            chunk_size=chunk_size, initial_state=initial_state, output_final_state=output_final_state,
        )

    ok_h, msg_h = check_hopper_triton_guard()
    require(ok_h, f"Hopper Dory 2.0 guard blocked fused kernel: {msg_h}")
    out_hd = _dispatch_sibling_hd_kernel(
        query, key, value, g, beta, chunk_size=chunk_size,
        initial_state=initial_state, output_final_state=output_final_state,
        backend=backend,
    )
    if out_hd is not None:
        return out_hd
    require(backend != "triton", "backend='triton' requested but fused_householder_delta kernel not available")
    _LAST_HD_BACKEND_USED = "python_ref"
    return chunk_gated_delta_rule_ref(
        query, key, value, g, beta,
        chunk_size=chunk_size, initial_state=initial_state, output_final_state=output_final_state,
    )


def step_gated_delta_rule(
    q_t: torch.Tensor,
    k_t: torch.Tensor,
    v_t: torch.Tensor,
    g_t: torch.Tensor,
    beta_t: torch.Tensor,
    state: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Exact single-token O(H * dk * dv) recurrence for streaming & CUDA-Graph decode."""
    orig_dtype = q_t.dtype
    work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
    with torch.amp.autocast(device_type=q_t.device.type, enabled=False):
        dk = q_t.shape[-1]
        q = l2norm(q_t.to(work_dtype), dim=-1) * (dk ** -0.5)
        k = l2norm(k_t.to(work_dtype), dim=-1)
        v = v_t.to(work_dtype)
        g_e = g_t.to(work_dtype).exp().unsqueeze(-1).unsqueeze(-1)
        b = beta_t.to(work_dtype).unsqueeze(-1)

        s_dec = state.to(work_dtype) * g_e
        kv_mem = (s_dec * k.unsqueeze(-1)).sum(dim=-2)
        delta = (v - kv_mem) * b
        s_new = s_dec + k.unsqueeze(-1) * delta.unsqueeze(-2)
        y = (s_new * q.unsqueeze(-1)).sum(dim=-2)
        return y.to(orig_dtype), s_new


# ---------------------------------------------------------------------------
# 2. Rigorous FP64 Certified Clustered Archive v3 (Supports ALiBi + NoPE + Sparse-Gather Hook!)
# ---------------------------------------------------------------------------


def safe_l2_norm_upper(x: torch.Tensor, dim: int = -1, keepdim: bool = False) -> torch.Tensor:
    """Overflow/underflow-safe FP64 outward-rounded upper bound on ||x||_2."""
    xf = x.to(torch.float64)
    d = int(xf.shape[dim])
    if d == 0:
        return torch.zeros_like(xf.sum(dim=dim, keepdim=keepdim))
    ax = xf.abs()
    s = ax.amax(dim=dim, keepdim=True)
    pos_inf = torch.full_like(s, float("inf"))
    s_safe = torch.where((s > 0.0) & torch.isfinite(s), s, torch.ones_like(s))
    u = ax / s_safe
    u_up = torch.nextafter(u, pos_inf)
    sq_up = torch.nextafter(u_up * u_up, pos_inf)
    ss = sq_up.sum(dim=dim, keepdim=True)
    gamma = (float(d + 4) * EPS64) / max(1e-12, 1.0 - float(d + 4) * EPS64)
    # R7 P0.2: Include normalized-space underflow floor (d+4)*TINY64 BEFORE scaling by s!
    ss_up = torch.nextafter(ss * (1.0 + gamma) + float(d + 4) * TINY64, pos_inf)
    rn = torch.nextafter(torch.sqrt(ss_up), pos_inf)
    out = torch.nextafter(s * rn, pos_inf)
    out = torch.where(s == 0.0, torch.zeros_like(out), out)
    out = torch.where(torch.isfinite(s), out, pos_inf)
    any_nan = torch.isnan(xf).any(dim=dim, keepdim=True)
    out = torch.where(any_nan, torch.full_like(out, float("nan")), out)
    return out if keepdim else out.squeeze(dim)


def safe_dot_bounds(a: torch.Tensor, b: torch.Tensor, dim: int = -1) -> tuple[torch.Tensor, torch.Tensor]:
    """Subnormal-safe FP64 outward-rounded [lo, hi] interval enclosing exact real a . b (incl. normalized underflow!)."""
    af = a.to(torch.float64)
    bf = b.to(torch.float64)
    d = int(af.shape[dim])
    sa = af.abs().amax(dim=dim, keepdim=True)
    sb = bf.abs().amax(dim=dim, keepdim=True)
    sa_safe = torch.where((sa > 0.0) & torch.isfinite(sa), sa, torch.ones_like(sa))
    sb_safe = torch.where((sb > 0.0) & torch.isfinite(sb), sb, torch.ones_like(sb))
    ua = af / sa_safe
    ub = bf / sb_safe
    prod_u = ua * ub
    dot_u = prod_u.sum(dim=dim)
    abs_u = prod_u.abs().sum(dim=dim)
    scale = (sa * sb).squeeze(dim)
    dot = dot_u * scale
    gamma = (float(d + 4) * EPS64) / max(1e-12, 1.0 - float(d + 4) * EPS64)
    # R7 P0.2: Account for underflow of normalized ua*ub BEFORE multiplying by scale (closes q=2^-520, k=2^460/2^1000!)
    err_u = abs_u * (2.0 * gamma) + float(d + 4) * TINY64
    err = err_u * scale + float(d + 4) * TINY64
    neg_inf = torch.full_like(dot, float("-inf"))
    pos_inf = torch.full_like(dot, float("inf"))
    lo = torch.nextafter(torch.nextafter(dot - err, neg_inf), neg_inf)
    hi = torch.nextafter(torch.nextafter(dot + err, pos_inf), pos_inf)
    zero_in = (sa.squeeze(dim) == 0.0) | (sb.squeeze(dim) == 0.0)
    bad = (~torch.isfinite(scale)) | torch.isnan(af).any(dim=dim) | torch.isnan(bf).any(dim=dim) | (~torch.isfinite(lo)) | (~torch.isfinite(hi))
    lo = torch.where(zero_in & (~bad), torch.zeros_like(lo), lo)
    hi = torch.where(zero_in & (~bad), torch.zeros_like(hi), hi)
    lo = torch.where(bad, torch.full_like(lo, float("nan")), lo)
    hi = torch.where(bad, torch.full_like(hi, float("nan")), hi)
    return lo, hi


def _indep_dot_bounds_fp64(a: torch.Tensor, b: torch.Tensor, dim: int = -1) -> tuple[torch.Tensor, torch.Tensor]:
    """Standalone verifier dot-product interval (zero shared producer helpers, R2-4 + R7 P0.2 underflow-safe)."""
    af = a.to(torch.float64)
    bf = b.to(torch.float64)
    d = int(af.shape[dim])
    sa = af.abs().amax(dim=dim, keepdim=True)
    sb = bf.abs().amax(dim=dim, keepdim=True)
    sa_s = torch.where((sa > 0.0) & torch.isfinite(sa), sa, torch.ones_like(sa))
    sb_s = torch.where((sb > 0.0) & torch.isfinite(sb), sb, torch.ones_like(sb))
    pu = (af / sa_s) * (bf / sb_s)
    sc = (sa * sb).squeeze(dim)
    dot = pu.sum(dim=dim) * sc
    ab_u = pu.abs().sum(dim=dim)
    gam = (float(d + 4) * EPS64) / max(1e-12, 1.0 - float(d + 4) * EPS64)
    err = (ab_u * (2.0 * gam) + float(d + 4) * TINY64) * sc + float(d + 4) * TINY64
    neg_inf = torch.full_like(dot, float("-inf"))
    pos_inf = torch.full_like(dot, float("inf"))
    lo = torch.nextafter(torch.nextafter(dot - err, neg_inf), neg_inf)
    hi = torch.nextafter(torch.nextafter(dot + err, pos_inf), pos_inf)
    z = (sa.squeeze(dim) == 0.0) | (sb.squeeze(dim) == 0.0)
    bad = (~torch.isfinite(sc)) | torch.isnan(af).any(dim=dim) | torch.isnan(bf).any(dim=dim) | (~torch.isfinite(lo)) | (~torch.isfinite(hi))
    lo = torch.where(z & (~bad), torch.zeros_like(lo), lo)
    hi = torch.where(z & (~bad), torch.zeros_like(hi), hi)
    lo = torch.where(bad, torch.full_like(lo, float("nan")), lo)
    hi = torch.where(bad, torch.full_like(hi, float("nan")), hi)
    return lo, hi


def _indep_logsumexp_lower_fp64(dot_lo: torch.Tensor, mask: torch.Tensor) -> torch.Tensor:
    Hq = dot_lo.shape[0]
    neg_inf = torch.full((Hq, 1), float("-inf"), dtype=torch.float64, device=dot_lo.device)
    n_valid = mask.to(torch.float64).sum(dim=-1, keepdim=True)
    has_any = n_valid > 0.0
    any_bad = (mask & (~torch.isfinite(dot_lo))).any(dim=-1, keepdim=True)
    safe_d = torch.where(mask & (~any_bad), dot_lo, torch.full_like(dot_lo, float("-inf")))
    m_max = safe_d.amax(dim=-1, keepdim=True)
    shifted = torch.where(mask & (~any_bad), safe_d - m_max, torch.full_like(dot_lo, -1000.0))
    ex = torch.where(mask & (~any_bad), torch.exp(shifted.clamp_min(-745.0)) * (1.0 - 8.0 * EPS64), torch.zeros_like(dot_lo))
    s_sum = ex.sum(dim=-1, keepdim=True)
    gam = ((n_valid + 4.0) * EPS64) / (1.0 - (n_valid + 4.0) * EPS64).clamp_min(1e-12)
    s_lo = (s_sum * (1.0 - 2.0 * gam)).clamp_min(1.0 - 16.0 * EPS64)
    ls = torch.log(s_lo)
    ls_lo = torch.nextafter(ls - 8.0 * EPS64 * (ls.abs() + 1.0), neg_inf)
    raw = m_max + ls_lo
    res = torch.nextafter(raw - 4.0 * EPS64 * (raw.abs() + 1.0), neg_inf)
    return torch.where(has_any & (~any_bad), res, torch.full_like(res, float("nan")))


def _indep_logsumexp_exact_fp64(scores: torch.Tensor, mask: torch.Tensor) -> torch.Tensor:
    """Exact FP64 logsumexp for verifier m_lb <= true_lse check (avoids P0.4 reduction-order false rejections)."""
    Hq = scores.shape[0]
    n_valid = mask.to(torch.float64).sum(dim=-1, keepdim=True)
    has_any = n_valid > 0.0
    any_bad = (mask & (~torch.isfinite(scores))).any(dim=-1, keepdim=True)
    safe_s = torch.where(mask & (~any_bad), scores, torch.full_like(scores, float("-inf")))
    m_max = safe_s.amax(dim=-1, keepdim=True)
    shifted = torch.where(mask & (~any_bad), safe_s - m_max, torch.full_like(scores, -1000.0))
    ex = torch.where(mask & (~any_bad), torch.exp(shifted.clamp_min(-745.0)), torch.zeros_like(scores))
    s_sum = ex.sum(dim=-1, keepdim=True).clamp_min(1.0)
    res = m_max + torch.log(s_sum)
    return torch.where(has_any & (~any_bad), res, torch.full_like(res, float("nan")))


def _indep_log_suffix_upper_fp64(ub_drop: torch.Tensor, cnt_drop: torch.Tensor, m_lb: torch.Tensor, drop_mask: torch.Tensor) -> torch.Tensor:
    Hq, C = ub_drop.shape
    pos_inf = torch.full((Hq,), float("inf"), dtype=torch.float64, device=ub_drop.device)
    neg_inf = torch.full((Hq,), float("-inf"), dtype=torch.float64, device=ub_drop.device)
    lc = torch.log(cnt_drop.clamp_min(1.0))
    lc_up = torch.nextafter(lc * (1.0 + 4.0 * EPS64) + 4.0 * EPS64, torch.full_like(lc, float("inf")))
    raw_l = lc_up + (ub_drop - m_lb)
    pad_l = 8.0 * EPS64 * (lc_up.abs() + ub_drop.abs() + m_lb.abs() + 1.0)
    l_up = torch.nextafter(torch.nextafter(raw_l + pad_l, torch.full_like(raw_l, float("inf"))), torch.full_like(raw_l, float("inf")))
    l_mat = torch.where(drop_mask, l_up, torch.full_like(l_up, float("-inf")))
    has_any = drop_mask.any(dim=-1)
    any_nan = torch.where(drop_mask, torch.isnan(l_mat), torch.zeros_like(drop_mask)).any(dim=-1)
    any_inf = torch.where(drop_mask, l_mat == float("inf"), torch.zeros_like(drop_mask)).any(dim=-1)
    l_max = l_mat.amax(dim=-1, keepdim=True)
    shift = torch.where(drop_mask & (~any_nan.unsqueeze(-1)) & (~any_inf.unsqueeze(-1)), l_mat - l_max, torch.full_like(l_mat, -1000.0))
    exp_up = torch.where(drop_mask, torch.exp(shift.clamp_min(-745.0)) * (1.0 + 8.0 * EPS64) + TINY64, torch.zeros_like(l_mat))
    gam = (float(C + 4) * EPS64) / max(1e-12, 1.0 - float(C + 4) * EPS64)
    s_up = exp_up.sum(dim=-1) * (1.0 + 2.0 * gam)
    ls_up = torch.log(s_up.clamp_min(TINY64))
    ls_up = torch.nextafter(ls_up + 8.0 * EPS64 * (ls_up.abs() + 1.0), pos_inf)
    lm0 = l_max.squeeze(-1)
    tot = lm0 + ls_up
    tot = torch.nextafter(tot + 4.0 * EPS64 * (tot.abs() + 1.0), pos_inf)
    out = torch.where(has_any, tot, neg_inf)
    return torch.where(any_nan | any_inf, pos_inf, out)


def _indep_exact_attn_fp64(
    q64: torch.Tensor,
    base_k64: torch.Tensor,
    base_v64: torch.Tensor,
    base_bias64: torch.Tensor,
    kc: torch.Tensor | None,
    vc: torch.Tensor | None,
    mk: torch.Tensor | None,
    clus_bias64: torch.Tensor | None,
) -> torch.Tensor:
    Hq = q64.shape[0]
    sc_b = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1) + base_bias64
    if kc is None or vc is None or mk is None or clus_bias64 is None:
        probs = F.softmax(sc_b, dim=-1)
        return (probs.unsqueeze(1) @ base_v64).squeeze(1)
    C, M = kc.shape[1], kc.shape[2]
    dk, dv = kc.shape[-1], vc.shape[-1]
    sc_c = ((q64.unsqueeze(1) @ kc.reshape(Hq, C * M, dk).transpose(-1, -2)).squeeze(1) + clus_bias64.reshape(Hq, C * M)).masked_fill(~mk.reshape(Hq, C * M), float("-inf"))
    probs = F.softmax(torch.cat((sc_b, sc_c), dim=-1), dim=-1)
    nb = base_k64.shape[1]
    return (probs[:, :nb].unsqueeze(1) @ base_v64).squeeze(1) + (probs[:, nb:].unsqueeze(1) @ vc.reshape(Hq, C * M, dv)).squeeze(1)


def _alibi_bias_upper_fp64(slopes: torch.Tensor, query_pos: int, pos_val: torch.Tensor) -> torch.Tensor:
    """Outward-rounded FP64 upper bound on -m_h * (query_pos - pos_val) for m_h >= 0."""
    m = slopes.to(torch.float64)
    while m.ndim < pos_val.ndim:
        m = m.unsqueeze(-1)
    dist = float(query_pos) - pos_val.to(torch.float64)
    raw = -m * dist
    pos_inf = torch.full_like(raw, float("inf"))
    pad = 8.0 * EPS64 * (raw.abs() + 1.0)
    up = torch.nextafter(raw + pad, pos_inf)
    return torch.where(m == 0.0, torch.zeros_like(raw), up)


def _alibi_bias_lower_fp64(slopes: torch.Tensor, query_pos: int, pos_val: torch.Tensor) -> torch.Tensor:
    """Outward-rounded FP64 lower bound on -m_h * (query_pos - pos_val) for m_h >= 0."""
    m = slopes.to(torch.float64)
    while m.ndim < pos_val.ndim:
        m = m.unsqueeze(-1)
    dist = float(query_pos) - pos_val.to(torch.float64)
    raw = -m * dist
    neg_inf = torch.full_like(raw, float("-inf"))
    pad = 8.0 * EPS64 * (raw.abs() + 1.0)
    lo = torch.nextafter(raw - pad, neg_inf)
    return torch.where(m == 0.0, torch.zeros_like(raw), lo)


class ClusteredCertifiedArchiveV3:
    """R2-1..R2-4 + ALiBi-aware certified spherical K-means KV archive with BF16 sparse-gather hook."""

    def __init__(
        self,
        k_null: torch.Tensor,
        v_null: torch.Tensor,
        alibi_slopes: tuple[float, ...] = (0.0, 0.0, 0.0, 0.0),
        n_clusters: int = 128,
        n_iters: int = 6,
    ):
        require(k_null.ndim == 2 and v_null.ndim == 2 and k_null.shape[0] == v_null.shape[0], "Expected (H, d) null KV")
        self.H = int(k_null.shape[0])
        require(len(alibi_slopes) == self.H and all(s >= 0.0 and math.isfinite(s) for s in alibi_slopes), f"Invalid alibi_slopes: {alibi_slopes}")
        self.dk = int(k_null.shape[1])
        self.dv = int(v_null.shape[1])
        self.device = k_null.device
        self.work_dtype = k_null.dtype
        self.n_clusters_target = int(n_clusters)
        self.n_iters = int(n_iters)
        self.alibi_slopes_tuple = tuple(float(s) for s in alibi_slopes)
        self.alibi_slopes = torch.tensor(self.alibi_slopes_tuple, dtype=torch.float64, device=self.device)

        self.k_null = k_null.detach().clone()
        self.v_null = v_null.detach().clone()

        self.k_clus: torch.Tensor | None = None
        self.v_clus: torch.Tensor | None = None
        self.k_clus_work: torch.Tensor | None = None
        self.v_clus_work: torch.Tensor | None = None
        self.pos_clus: torch.Tensor | None = None
        self.pos_min: torch.Tensor | None = None
        self.pos_max: torch.Tensor | None = None
        self.max_clustered_pos: int = -1
        self._is_chronological: bool = False
        self.clus_mask: torch.Tensor | None = None
        self.clus_counts: torch.Tensor | None = None
        self.box_lo: torch.Tensor | None = None
        self.box_hi: torch.Tensor | None = None
        self.ball_mu: torch.Tensor | None = None
        self.ball_rho: torch.Tensor | None = None
        # Pluggable WD-CSD Kubo-Ando congruence buffers (L_q @ L_k_inv = I; optional)
        self.wd_L_q: torch.Tensor | None = None
        self.wd_L_k_inv: torch.Tensor | None = None
        self.wd_L_q_norm: torch.Tensor | None = None
        self.wd_inv_res_up: torch.Tensor | None = None
        self.wd_rho: torch.Tensor | None = None
        self.wd_calibrated_max_pos: int = -1
        self.n_clusters: int = 0
        self.clustered_tokens: int = 0
        self.total_tokens: int = 0

        self.tail_k: list[torch.Tensor] = []
        self.tail_v: list[torch.Tensor] = []
        self.tail_pos: list[int] = []
        self._tail_pos_sequential: bool = True
        self._v_max_val: float = 0.0
        self._v_max_t: torch.Tensor = torch.zeros((), dtype=torch.float64, device=self.device)
        self._v_max_dirty: bool = False
        self._v_dom_ok_t: torch.Tensor = torch.tensor(True, dtype=torch.bool, device=self.device)
        self._k_max_val: float = 0.0
        self._k_max_t: torch.Tensor = torch.zeros((), dtype=torch.float64, device=self.device)
        self._k_max_dirty: bool = False
        self._k_dom_ok_t: torch.Tensor = torch.tensor(True, dtype=torch.bool, device=self.device)
        self._last_q_norm_val: float = float("nan")
        self._last_q_norm_t: torch.Tensor = torch.full((), float("nan"), dtype=torch.float64, device=self.device)
        self._last_q_norm_dirty: bool = False
        self._update_vmax_from_tensor(self.v_null, sync=True)
        self._update_kmax_from_tensor(self.k_null, sync=True)

        self._zero_f64_t = torch.zeros((), dtype=torch.float64, device=self.device)
        self._zero_i64_t = torch.zeros((), dtype=torch.long, device=self.device)
        self._true_t = torch.tensor(True, dtype=torch.bool, device=self.device)
        self.last_pruned_tokens: int = 0
        self.last_total_causal_tokens: int = 0
        self.last_pruned_clusters: int = 0
        self.last_total_clusters: int = 0
        self.last_cert_ok: bool = True
        self.last_cert_ok_t: torch.Tensor = self._true_t
        self.last_pruned_tokens_t: torch.Tensor = self._zero_f64_t
        self.last_pruned_clusters_t: torch.Tensor = self._zero_i64_t
        self.last_kept_cluster_mask: torch.Tensor | None = None
        self.last_ub: torch.Tensor | None = None
        self.last_m_lb: torch.Tensor | None = None
        self.last_m_lb_cluster_mask: torch.Tensor | None = None
        self.last_query_pos: int = 0
        self.last_out_dtype: torch.dtype | None = None
        self.last_sparse_backend_used: str = "unqueried"
        self.last_sparse_logit_accum_dtype: str = "unknown"
        self.cluster_mode: str = "unbuilt"
        self.head_cluster_policy: list[str] = ["unbuilt"] * self.H

    def clone(self) -> "ClusteredCertifiedArchiveV3":
        dup = ClusteredCertifiedArchiveV3(
            self.k_null.clone(), self.v_null.clone(),
            alibi_slopes=self.alibi_slopes_tuple,
            n_clusters=self.n_clusters_target, n_iters=self.n_iters,
        )
        dup.k_clus = None if self.k_clus is None else self.k_clus.clone()
        dup.v_clus = None if self.v_clus is None else self.v_clus.clone()
        dup.k_clus_work = None if self.k_clus_work is None else self.k_clus_work.clone()
        dup.v_clus_work = None if self.v_clus_work is None else self.v_clus_work.clone()
        dup.pos_clus = None if self.pos_clus is None else self.pos_clus.clone()
        dup.pos_min = None if self.pos_min is None else self.pos_min.clone()
        dup.pos_max = None if self.pos_max is None else self.pos_max.clone()
        dup.max_clustered_pos = self.max_clustered_pos
        dup._is_chronological = self._is_chronological
        dup.cluster_mode = self.cluster_mode
        dup.head_cluster_policy = list(self.head_cluster_policy)
        dup.clus_mask = None if self.clus_mask is None else self.clus_mask.clone()
        dup.clus_counts = None if self.clus_counts is None else self.clus_counts.clone()
        dup.box_lo = None if self.box_lo is None else self.box_lo.clone()
        dup.box_hi = None if self.box_hi is None else self.box_hi.clone()
        dup.ball_mu = None if self.ball_mu is None else self.ball_mu.clone()
        dup.ball_rho = None if self.ball_rho is None else self.ball_rho.clone()
        dup.wd_L_q = None if self.wd_L_q is None else self.wd_L_q.clone()
        dup.wd_L_k_inv = None if self.wd_L_k_inv is None else self.wd_L_k_inv.clone()
        dup.wd_L_q_norm = None if self.wd_L_q_norm is None else self.wd_L_q_norm.clone()
        dup.wd_inv_res_up = None if self.wd_inv_res_up is None else self.wd_inv_res_up.clone()
        dup.wd_rho = None if self.wd_rho is None else self.wd_rho.clone()
        dup.wd_calibrated_max_pos = self.wd_calibrated_max_pos
        dup.n_clusters = self.n_clusters
        dup.clustered_tokens = self.clustered_tokens
        dup.total_tokens = self.total_tokens
        dup.tail_k = [t.clone() for t in self.tail_k]
        dup.tail_v = [t.clone() for t in self.tail_v]
        dup.tail_pos = list(self.tail_pos)
        dup._tail_pos_sequential = self._tail_pos_sequential
        dup._v_max_val = self._v_max_val
        dup._v_max_t = self._v_max_t.clone()
        dup._v_max_dirty = self._v_max_dirty
        dup._v_dom_ok_t = self._v_dom_ok_t.clone()
        dup._k_max_val = self._k_max_val
        dup._k_max_t = self._k_max_t.clone()
        dup._k_max_dirty = self._k_max_dirty
        dup._k_dom_ok_t = self._k_dom_ok_t.clone()
        dup._last_q_norm_val = self._last_q_norm_val
        dup._last_q_norm_t = self._last_q_norm_t.clone()
        dup._last_q_norm_dirty = self._last_q_norm_dirty
        dup.last_out_dtype = self.last_out_dtype
        return dup

    @property
    def last_q_norm_max(self) -> float:
        if self._last_q_norm_dirty:
            self._last_q_norm_val = float(self._last_q_norm_t.item())
            self._last_q_norm_dirty = False
        return self._last_q_norm_val

    @property
    def v_max(self) -> float:
        if self._v_max_dirty:
            mx = float(self._v_max_t.item())
            if not math.isfinite(mx) or not math.isfinite(self._v_max_val):
                self._v_max_val = float("nan")
            elif mx > self._v_max_val:
                self._v_max_val = mx
            self._v_max_dirty = False
        return self._v_max_val

    @property
    def k_max(self) -> float:
        if self._k_max_dirty:
            mx = float(self._k_max_t.item())
            if not math.isfinite(mx) or not math.isfinite(self._k_max_val):
                self._k_max_val = float("nan")
            elif mx > self._k_max_val:
                self._k_max_val = mx
            self._k_max_dirty = False
        return self._k_max_val

    def _update_vmax_from_tensor(self, v: torch.Tensor, sync: bool = True) -> None:
        with _NoTF32(), torch.amp.autocast(device_type=v.device.type, enabled=False):
            vf64 = v.to(torch.float64)
            n_up = safe_l2_norm_upper(vf64, dim=-1)
            if n_up.numel() == 0:
                return
            v_in_dom = torch.isfinite(vf64).all() & (vf64.abs() <= MAX_CERTIFIED_V_ABS).all()
            self._v_dom_ok_t = self._v_dom_ok_t & v_in_dom
            mx_t = n_up.max()
            nan_t = torch.full_like(self._v_max_t, float("nan"))
            both_fin = torch.isfinite(self._v_max_t) & torch.isfinite(n_up).all() & torch.isfinite(mx_t)
            self._v_max_t = torch.where(both_fin, torch.maximum(self._v_max_t, mx_t), nan_t)
            if sync:
                mx = float(self._v_max_t.item())
                self._v_max_val = mx if math.isfinite(mx) else float("nan")
                self._v_max_dirty = False
            else:
                self._v_max_dirty = True

    def _update_kmax_from_tensor(self, k: torch.Tensor, sync: bool = True) -> None:
        with _NoTF32(), torch.amp.autocast(device_type=k.device.type, enabled=False):
            kf64 = k.to(torch.float64)
            n_up = safe_l2_norm_upper(kf64, dim=-1)
            if n_up.numel() == 0:
                return
            k_in_dom = torch.isfinite(kf64).all() & (kf64.abs() <= MAX_CERTIFIED_K_ABS).all()
            self._k_dom_ok_t = self._k_dom_ok_t & k_in_dom
            mx_t = n_up.max()
            nan_t = torch.full_like(self._k_max_t, float("nan"))
            both_fin = torch.isfinite(self._k_max_t) & torch.isfinite(n_up).all() & torch.isfinite(mx_t)
            self._k_max_t = torch.where(both_fin, torch.maximum(self._k_max_t, mx_t), nan_t)
            if sync:
                mx = float(self._k_max_t.item())
                self._k_max_val = mx if math.isfinite(mx) else float("nan")
                self._k_max_dirty = False
            else:
                self._k_max_dirty = True

    def _tail_pos_tensor(self) -> torch.Tensor:
        n_tail = len(self.tail_pos)
        if n_tail == 0:
            return torch.empty(0, dtype=torch.float64, device=self.device)
        if self._tail_pos_sequential:
            start = self.tail_pos[0]
            return torch.arange(start, start + n_tail, dtype=torch.float64, device=self.device)
        return torch.tensor(self.tail_pos, dtype=torch.float64, device=self.device)

    def _compute_enclosures_from_padded(
        self,
        k_pad: torch.Tensor,
        v_pad: torch.Tensor,
        pos_pad: torch.Tensor,
        mask: torch.Tensor,
    ) -> None:
        m3 = mask.unsqueeze(-1)
        pos_inf = torch.full_like(k_pad, float("inf"))
        neg_inf = torch.full_like(k_pad, float("-inf"))
        lo = torch.where(m3, k_pad, pos_inf).amin(dim=2)
        hi = torch.where(m3, k_pad, neg_inf).amax(dim=2)
        counts = mask.to(torch.float64).sum(dim=-1)
        nonempty = counts > 0.0
        lo = torch.where(nonempty.unsqueeze(-1), lo, torch.zeros_like(lo))
        hi = torch.where(nonempty.unsqueeze(-1), hi, torch.zeros_like(hi))

        p_min = torch.where(mask, pos_pad, torch.full_like(pos_pad, float("inf"))).amin(dim=2)
        p_min = torch.where(nonempty, p_min, torch.zeros_like(p_min))
        p_max = torch.where(mask, pos_pad, torch.full_like(pos_pad, float("-inf"))).amax(dim=2)
        p_max = torch.where(nonempty, p_max, torch.zeros_like(p_max))

        mu = 0.5 * (lo + hi)
        inf_m = (~torch.isfinite(mu)) & nonempty.unsqueeze(-1)
        mu = torch.where(inf_m, 0.5 * lo + 0.5 * hi, mu)
        diff = torch.where(m3, k_pad - mu.unsqueeze(2), torch.zeros_like(k_pad))
        max_abs_d = diff.abs().amax(dim=-1)
        tol_c = torch.nextafter(
            (k_pad.abs() + mu.unsqueeze(2).abs()).amax(dim=-1) * (4.0 * EPS64) + TINY64,
            torch.full_like(max_abs_d, float("inf")),
        )
        r_each = safe_l2_norm_upper(diff, dim=-1) + math.sqrt(float(self.dk)) * tol_c
        r_each = torch.where(mask, r_each, torch.zeros_like(r_each))
        rho = torch.nextafter(r_each.amax(dim=-1), torch.full_like(counts, float("inf")))
        rho = torch.where(nonempty, rho, torch.zeros_like(rho))

        self.k_clus = k_pad
        self.v_clus = v_pad
        # P1.5: Pre-cast contiguous work_dtype cluster KV ONCE at prefill (zero per-step O(T) recast!)
        self.k_clus_work = k_pad.to(self.work_dtype).contiguous()
        self.v_clus_work = v_pad.to(self.work_dtype).contiguous()
        self.pos_clus = pos_pad
        self.pos_min = p_min
        self.pos_max = p_max
        self.max_clustered_pos = int(pos_pad[mask].max().item()) if bool(mask.any().item()) else -1
        self.clus_mask = mask
        self.clus_counts = counts
        self.box_lo = lo
        self.box_hi = hi
        self.ball_mu = mu
        self.ball_rho = rho
        self.wd_rho = None
        self.n_clusters = int(k_pad.shape[1])
        self.clustered_tokens = int(mask[0].sum().item()) if self.H > 0 else 0
        if self.wd_L_q is not None and self.wd_L_k_inv is not None:
            self._recompute_wd_radii()

    def _recompute_wd_radii(self) -> None:
        """Compute exact outward-rounded FP64 whitened radii rho_wd[h, c] >= max_{i in c} ||L_k_inv (k_i - mu_c)||_2."""
        if self.k_clus is None or self.ball_mu is None or self.clus_mask is None or self.clus_counts is None or self.wd_L_k_inv is None:
            self.wd_rho = None
            return
        with _NoTF32(), torch.amp.autocast(device_type=self.device.type, enabled=False):
            m3 = self.clus_mask.unsqueeze(-1)
            diff = torch.where(m3, self.k_clus - self.ball_mu.unsqueeze(2), torch.zeros_like(self.k_clus))  # (H, C, M, dk)
            l_inv_t = self.wd_L_k_inv.transpose(-1, -2)  # (H, dk, dk)
            diff_wd = torch.einsum("hcmd,hde->hcme", diff, l_inv_t)
            l_inv_norm = safe_l2_norm_upper(self.wd_L_k_inv.reshape(self.H, -1), dim=-1).view(self.H, 1, 1)
            raw_norm = safe_l2_norm_upper(diff, dim=-1)
            # Explicit Higham FP64 matvec + subtraction roundoff allowance
            mv_pad = (8.0 * float(self.dk) * EPS64) * (raw_norm + 1.0) * (l_inv_norm + 1.0) + float(self.dk) * TINY64
            r_wd = safe_l2_norm_upper(diff_wd, dim=-1) + mv_pad
            r_wd = torch.where(self.clus_mask, r_wd, torch.zeros_like(r_wd))
            rho_wd = torch.nextafter(r_wd.amax(dim=-1), torch.full_like(self.clus_counts, float("inf")))
            self.wd_rho = torch.where(self.clus_counts > 0.0, rho_wd, torch.zeros_like(rho_wd))

    def set_wd_csd_congruence(self, L_q: torch.Tensor | None, L_k_inv: torch.Tensor | None, tol: float = 1e-11) -> float:
        """Plug-in WD-CSD congruence pair (L_q, L_k_inv) with exact outward-rounded inverse residual slack."""
        if L_q is None or L_k_inv is None:
            self.wd_L_q = None
            self.wd_L_k_inv = None
            self.wd_L_q_norm = None
            self.wd_inv_res_up = None
            self.wd_rho = None
            self.wd_calibrated_max_pos = -1
            return 0.0
        require(tuple(L_q.shape) == (self.H, self.dk, self.dk) and tuple(L_k_inv.shape) == (self.H, self.dk, self.dk),
                f"Expected ({self.H}, {self.dk}, {self.dk}) congruence matrices")
        lq = L_q.detach().to(device=self.device, dtype=torch.float64).clone()
        lk = L_k_inv.detach().to(device=self.device, dtype=torch.float64).clone()
        require(bool(torch.isfinite(lq).all().item()) and bool(torch.isfinite(lk).all().item()), "Non-finite WD-CSD matrices")
        eye = torch.eye(self.dk, dtype=torch.float64, device=self.device).unsqueeze(0).expand(self.H, -1, -1)
        res_mat = torch.matmul(lq, lk) - eye
        inv_err_per_h = safe_l2_norm_upper(res_mat.reshape(self.H, -1), dim=-1)
        inv_err = float(inv_err_per_h.max().item())
        require(math.isfinite(inv_err) and inv_err <= tol, f"WD-CSD congruence L_q @ L_k_inv != I: err={inv_err:.3e} > {tol:.3e}")
        lq_frob = safe_l2_norm_upper(lq.reshape(self.H, -1), dim=-1)
        lk_frob = safe_l2_norm_upper(lk.reshape(self.H, -1), dim=-1)
        # Rigorous outward-rounded upper bound on ||L_q @ L_k_inv - I||_2 <= ||L_q @ L_k_inv - I||_F
        res_pad = (8.0 * float(self.dk) * EPS64) * (lq_frob * lk_frob + math.sqrt(float(self.dk))) + float(self.dk) * TINY64
        pos_inf_h = torch.full_like(inv_err_per_h, float("inf"))
        self.wd_L_q = lq
        self.wd_L_k_inv = lk
        self.wd_L_q_norm = lq_frob
        self.wd_inv_res_up = torch.nextafter(inv_err_per_h + res_pad, pos_inf_h)
        self.wd_calibrated_max_pos = -1
        self._recompute_wd_radii()
        return inv_err

    @staticmethod
    def _spd_pow_fp64(mat_sym: torch.Tensor, power: float, eig_floor: float = 1e-30) -> torch.Tensor:
        w, v = torch.linalg.eigh(mat_sym)
        w_c = w.clamp_min(eig_floor)
        return torch.matmul(v * (w_c ** power).unsqueeze(-2), v.transpose(-1, -2))

    def calibrate_wd_csd(
        self,
        q_calib: torch.Tensor,
        eps_q: float = 1e-4,
        eps_k: float = 1e-4,
        max_cond: float = 16.0,
        metric_mode: str = "wd_csd",
        max_pos: int | None = None,
    ) -> dict[str, Any]:
        """Self-contained FP64 Kubo-Ando WD-CSD solver (max_cond=16 Pareto knee, zero external path)."""
        require(self.k_clus is not None and self.ball_mu is not None and self.clus_mask is not None, "Build clusters before WD-CSD calibration")
        require(q_calib.ndim == 3 and q_calib.shape[0] == self.H and q_calib.shape[2] == self.dk and q_calib.shape[1] >= 1,
                f"Expected q_calib ({self.H}, N_q, {self.dk}), got {tuple(q_calib.shape)}")
        require(metric_mode in ("wd_csd", "identity"), f"Unsupported metric_mode: {metric_mode}")
        require(math.isfinite(eps_q) and eps_q > 0.0 and math.isfinite(eps_k) and eps_k > 0.0 and math.isfinite(max_cond) and max_cond >= 1.0,
                "Invalid WD-CSD hyperparameters")
        with _NoTF32(), torch.amp.autocast(device_type=self.device.type, enabled=False):
            q64 = q_calib.detach().to(device=self.device, dtype=torch.float64)
            require(bool(torch.isfinite(q64).all().item()), "Non-finite q_calib in calibrate_wd_csd")
            eye = torch.eye(self.dk, dtype=torch.float64, device=self.device).unsqueeze(0).expand(self.H, -1, -1).clone()
            if metric_mode == "identity":
                inv_err = self.set_wd_csd_congruence(eye, eye)
                return {"backend": "kubo_ando_fp64_builtin", "metric_mode": "identity", "invariance_err_fp64": inv_err, "max_cond_L": 1.0}

            sigma_q = torch.matmul(q64.transpose(-1, -2), q64) / float(q64.shape[1])
            sigma_q = 0.5 * (sigma_q + sigma_q.transpose(-1, -2))
            if max_pos is not None and self.pos_max is not None:
                calib_mask = self.clus_mask & (self.pos_max <= float(max_pos)).unsqueeze(-1)
                eff_cal_max_pos = int(max_pos)
            else:
                calib_mask = self.clus_mask
                eff_cal_max_pos = self.max_clustered_pos
            m3 = calib_mask.unsqueeze(-1)
            dk_in = torch.where(m3, self.k_clus - self.ball_mu.unsqueeze(2), torch.zeros_like(self.k_clus))
            dk_flat = dk_in.reshape(self.H, -1, self.dk)
            denom = calib_mask.to(torch.float64).sum(dim=(1, 2)).clamp_min(1.0).view(self.H, 1, 1)
            sigma_k = torch.matmul(dk_flat.transpose(-1, -2), dk_flat) / denom
            sigma_k = 0.5 * (sigma_k + sigma_k.transpose(-1, -2))

            sq_raw = sigma_q.diagonal(dim1=-2, dim2=-1).sum(dim=-1) / float(self.dk)
            sk_raw = sigma_k.diagonal(dim1=-2, dim2=-1).sum(dim=-1) / float(self.dk)
            vanish = (sq_raw <= 1e-15) & (sk_raw <= 1e-15)
            sq_eff = torch.where(vanish[:, None, None], eye, sigma_q)
            sk_eff = torch.where(vanish[:, None, None], eye, sigma_k)
            sq_sc = (sq_eff.diagonal(dim1=-2, dim2=-1).sum(dim=-1) / float(self.dk)).clamp_min(1e-12)
            sk_sc = (sk_eff.diagonal(dim1=-2, dim2=-1).sum(dim=-1) / float(self.dk)).clamp_min(1e-12)
            a_inv = 0.5 * (sq_eff / sq_sc[:, None, None] + eps_q * eye)
            a_inv = a_inv + a_inv.transpose(-1, -2)
            b_mat = 0.5 * (sk_eff / sk_sc[:, None, None] + eps_k * eye)
            b_mat = b_mat + b_mat.transpose(-1, -2)

            a_inv_half = self._spd_pow_fp64(a_inv, 0.5)
            a_half = self._spd_pow_fp64(a_inv, -0.5)
            c_mat = torch.matmul(torch.matmul(a_inv_half, b_mat), a_inv_half)
            c_mat = 0.5 * (c_mat + c_mat.transpose(-1, -2))
            c_half = self._spd_pow_fp64(c_mat, 0.5)
            m_raw = torch.matmul(torch.matmul(a_half, c_half), a_half)
            m_raw = 0.5 * (m_raw + m_raw.transpose(-1, -2))

            w_m, v_m = torch.linalg.eigh(m_raw)
            w_m = w_m.clamp_min(1e-30)
            # Symmetric geometric-mean-preserving condition clamp so cond(L) <= max_cond
            gmean = torch.exp(torch.log(w_m).mean(dim=-1, keepdim=True))
            w_n = w_m / gmean
            w_clamped = w_n.clamp(min=1.0 / max_cond, max=max_cond)
            # Ensure ratio max/min <= max_cond^2 so sqrt(max/min) <= max_cond
            s_q = torch.sqrt(w_clamped)
            s_k_inv = 1.0 / s_q
            lq = torch.matmul(v_m * s_q.unsqueeze(-2), v_m.transpose(-1, -2))
            lk_inv = torch.matmul(v_m * s_k_inv.unsqueeze(-2), v_m.transpose(-1, -2))
            lq = torch.where(vanish[:, None, None], eye, lq)
            lk_inv = torch.where(vanish[:, None, None], eye, lk_inv)
            cond_l = (s_q.amax(dim=-1) / s_q.amin(dim=-1).clamp_min(1e-30))
            cond_l = torch.where(vanish, torch.ones_like(cond_l), cond_l)
            inv_err = self.set_wd_csd_congruence(lq, lk_inv)
            self.wd_calibrated_max_pos = eff_cal_max_pos
            return {
                "backend": "kubo_ando_fp64_builtin",
                "metric_mode": metric_mode,
                "invariance_err_fp64": inv_err,
                "max_cond_L": float(cond_l.max().item()),
            }

    def build_prefill_clusters(
        self,
        keys: torch.Tensor,
        vals: torch.Tensor,
        chronological: bool = False,
        block_size: int = 16,
        hybrid_alibi_chronological: bool = True,
    ) -> None:
        require(keys.ndim == 3 and vals.ndim == 3 and keys.shape[0] == self.H and vals.shape[0] == self.H, "Expected (H, T, d)")
        require(keys.shape[1] == vals.shape[1], "keys/vals T mismatch")
        self.k_clus = None; self.v_clus = None; self.k_clus_work = None; self.v_clus_work = None
        self.pos_clus = None; self.pos_min = None; self.pos_max = None; self.max_clustered_pos = -1
        self._is_chronological = bool(chronological)
        self.cluster_mode = "unbuilt"
        self.head_cluster_policy = ["unbuilt"] * self.H
        self.clus_mask = None; self.clus_counts = None
        self.box_lo = None; self.box_hi = None; self.ball_mu = None; self.ball_rho = None
        self.n_clusters = 0; self.clustered_tokens = 0
        self.tail_k.clear(); self.tail_v.clear(); self.tail_pos.clear()
        self._tail_pos_sequential = True
        self._v_max_val = 0.0
        self._v_max_t = torch.zeros((), dtype=torch.float64, device=self.device)
        self._v_max_dirty = False
        self._v_dom_ok_t = torch.tensor(True, dtype=torch.bool, device=self.device)
        self._k_max_val = 0.0
        self._k_max_t = torch.zeros((), dtype=torch.float64, device=self.device)
        self._k_max_dirty = False
        self._k_dom_ok_t = torch.tensor(True, dtype=torch.bool, device=self.device)
        self._update_vmax_from_tensor(self.v_null, sync=True)
        self._update_kmax_from_tensor(self.k_null, sync=True)

        T = int(keys.shape[1])
        self.total_tokens = T
        if T == 0:
            return
        with _NoTF32(), torch.amp.autocast(device_type=keys.device.type, enabled=False):
            # P0.3: Quantize keys/vals to stored archive work_dtype BEFORE building enclosures (0 storage gap!)
            k64 = keys.detach().to(self.work_dtype).to(torch.float64).clone()
            v64 = vals.detach().to(self.work_dtype).to(torch.float64).clone()
            pos64 = torch.arange(T, dtype=torch.float64, device=self.device).unsqueeze(0).expand(self.H, T).clone()
            self._update_vmax_from_tensor(v64)
            self._update_kmax_from_tensor(k64)

            if chronological:
                require(block_size >= 1, "block_size must be >= 1")
                n_full = T // block_size
                rem = T - n_full * block_size
                self.cluster_mode = "chronological"
                self.head_cluster_policy = ["chronological"] * self.H
                if n_full > 0:
                    kc = k64[:, : n_full * block_size].reshape(self.H, n_full, block_size, self.dk).clone()
                    vc = v64[:, : n_full * block_size].reshape(self.H, n_full, block_size, self.dv).clone()
                    pc = pos64[:, : n_full * block_size].reshape(self.H, n_full, block_size).clone()
                    mk = torch.ones(self.H, n_full, block_size, dtype=torch.bool, device=self.device)
                    self._compute_enclosures_from_padded(kc, vc, pc, mk)
                if rem > 0:
                    base = n_full * block_size
                    for i in range(rem):
                        self.tail_k.append(keys[:, base + i].detach().to(self.work_dtype).clone())
                        self.tail_v.append(vals[:, base + i].detach().to(self.work_dtype).clone())
                        self.tail_pos.append(base + i)
                return

            C = min(self.n_clusters_target, max(1, T // 8))
            if C <= 1:
                self.cluster_mode = "single_cluster"
                self.head_cluster_policy = ["single_cluster"] * self.H
                kc = k64.unsqueeze(1).clone()
                vc = v64.unsqueeze(1).clone()
                pc = pos64.unsqueeze(1).clone()
                mk = torch.ones(self.H, 1, T, dtype=torch.bool, device=self.device)
                self._compute_enclosures_from_padded(kc, vc, pc, mk)
                return

            # Stage-3 v3.1 Fix 4: Joint augmented-space (k_unit, w_p * pos/T) clustering on ALiBi heads (m_h > 0)
            # + spherical K-means on NoPE heads (m_h == 0)! Preserves BOTH ALiBi temporal decay (92%/71% at 4K cool)
            # AND angular key clustering (92%+ at 1K hot), matching the exact (d_k + 1)-dim ALiBi inner product!
            k_scale = k64.abs().amax(dim=-1, keepdim=True)
            k_s_safe = torch.where(k_scale > 0.0, k_scale, torch.ones_like(k_scale))
            k_unit = l2norm(k64 / k_s_safe, dim=-1, eps=1e-30)
            k_unit = torch.where(torch.isfinite(k_unit), k_unit, torch.zeros_like(k_unit))
            init_idx = torch.linspace(0, T - 1, steps=C, device=self.device).long()
            pos_norm = torch.linspace(0.0, 1.0, steps=T, dtype=torch.float64, device=self.device)
            assign = torch.zeros(self.H, T, dtype=torch.long, device=self.device)
            used_joint = False
            used_km = False
            policies: list[str] = []
            for h in range(self.H):
                m_h = float(self.alibi_slopes_tuple[h])
                if hybrid_alibi_chronological and m_h > 0.0:
                    w_p = (m_h * float(T)) / 8.0
                    feat = torch.cat((k_unit[h], (pos_norm * w_p).unsqueeze(-1)), dim=-1)
                    cent = feat[init_idx].clone()
                    feat_sq = feat.pow(2).sum(dim=-1, keepdim=True)
                    a_h = torch.zeros(T, dtype=torch.long, device=self.device)
                    for _ in range(self.n_iters):
                        cent_sq = cent.pow(2).sum(dim=-1).unsqueeze(0)
                        d2 = feat_sq + cent_sq - 2.0 * torch.matmul(feat, cent.transpose(-1, -2))
                        a_h = d2.argmin(dim=-1)
                        one_hot = F.one_hot(a_h, num_classes=C).to(torch.float64)
                        cnt = one_hot.sum(dim=0).unsqueeze(-1)
                        sums = torch.matmul(one_hot.transpose(-1, -2), feat)
                        cent = torch.where(cnt > 0.0, sums / cnt.clamp_min(1.0), cent)
                    assign[h] = a_h
                    policies.append("joint_pos_kmeans")
                    used_joint = True
                else:
                    ku_h = k_unit[h]
                    cent = ku_h[init_idx].clone()
                    a_h = torch.zeros(T, dtype=torch.long, device=self.device)
                    for _ in range(self.n_iters):
                        sims = torch.matmul(ku_h, cent.transpose(-1, -2))
                        a_h = sims.argmax(dim=-1)
                        one_hot = F.one_hot(a_h, num_classes=C).to(torch.float64)
                        cnt = one_hot.sum(dim=0).unsqueeze(-1)
                        sums = torch.matmul(one_hot.transpose(-1, -2), ku_h)
                        cent = torch.where(cnt > 0.0, l2norm(sums, dim=-1, eps=1e-30), cent)
                    assign[h] = a_h
                    policies.append("spherical_kmeans")
                    used_km = True
            self.head_cluster_policy = policies
            if used_joint and used_km:
                self.cluster_mode = "hybrid_alibi_joint_pos_nope_kmeans"
            elif used_joint:
                self.cluster_mode = "joint_pos_kmeans"
            else:
                self.cluster_mode = "spherical_kmeans"

            counts_hc = F.one_hot(assign, num_classes=C).sum(dim=1)
            m_max = max(1, int(counts_hc.max().item()))
            k_pad = torch.zeros(self.H, C, m_max, self.dk, dtype=torch.float64, device=self.device)
            v_pad = torch.zeros(self.H, C, m_max, self.dv, dtype=torch.float64, device=self.device)
            p_pad = torch.zeros(self.H, C, m_max, dtype=torch.float64, device=self.device)
            mask = torch.zeros(self.H, C, m_max, dtype=torch.bool, device=self.device)
            for h in range(self.H):
                sorted_c, perm = assign[h].sort(stable=True)
                c_cnt = counts_hc[h]
                c_starts = torch.cumsum(c_cnt, dim=0) - c_cnt
                local_pos = torch.arange(T, device=self.device) - c_starts[sorted_c]
                k_pad[h, sorted_c, local_pos] = k64[h, perm]
                v_pad[h, sorted_c, local_pos] = v64[h, perm]
                p_pad[h, sorted_c, local_pos] = pos64[h, perm]
                mask[h, sorted_c, local_pos] = True
            self._compute_enclosures_from_padded(k_pad, v_pad, p_pad, mask)

    def push_step(self, k_t: torch.Tensor, v_t: torch.Tensor, pos: int | None = None, sync_vmax: bool = True) -> None:
        kf = k_t.to(self.work_dtype).clone()
        vf = v_t.to(self.work_dtype).clone()
        p_idx = self.total_tokens if pos is None else int(pos)
        if self.tail_pos and p_idx != self.tail_pos[-1] + 1:
            self._tail_pos_sequential = False
        self.tail_k.append(kf)
        self.tail_v.append(vf)
        self.tail_pos.append(p_idx)
        self._update_vmax_from_tensor(vf, sync=sync_vmax)
        self._update_kmax_from_tensor(kf, sync=sync_vmax)
        self.total_tokens += 1

    def certified_error_bound(
        self,
        delta: float,
        out_dtype: torch.dtype | None = None,
        compare_both_cast: bool = False,
        q_scaled: torch.Tensor | None = None,
        logit_accum_dtype: str | None = None,
        query_pos: int | None = None,
    ) -> float:
        v_max_f = self.v_max
        if not (
            math.isfinite(delta) and 0.0 <= delta <= 1.0 and math.isfinite(v_max_f)
            and bool(self._v_dom_ok_t.item()) and bool(self._k_dom_ok_t.item())
        ):
            return float("nan")
        n_tok = max(1, self.total_tokens + 1)
        if float(n_tok) * EPS64 >= 0.01:
            return float("nan")
        gamma_n = (float(n_tok) * EPS64) / (1.0 - float(n_tok) * EPS64)
        # P0.2: Include final output query dtype rounding whenever lower precision than archive work_dtype!
        if out_dtype is not None:
            dt = out_dtype
        else:
            cand_dt = q_scaled.dtype if q_scaled is not None else self.last_out_dtype
            if cand_dt is not None and torch.finfo(cand_dt).eps > torch.finfo(self.work_dtype).eps:
                dt = cand_dt
            else:
                dt = self.work_dtype
        f_out = torch.finfo(dt)
        sqrt_dv_up = math.nextafter(math.sqrt(float(self.dv)), math.inf)
        acc_slack = (32.0 * float(self.dk + self.dv) * EPS64 + 16.0 * gamma_n * sqrt_dv_up) * v_max_f + sqrt_dv_up * TINY64
        n_casts = 2.0 if compare_both_cast else 1.0
        cast_slack = (
            n_casts * (0.5 * float(f_out.eps) * sqrt_dv_up * v_max_f + sqrt_dv_up * float(f_out.tiny))
            if dt != torch.float64
            else 0.0
        )
        # R5 P0.2: ALWAYS include universal Higham magnitude-dependent logit rounding slack across ALL dtypes (FP64/FP32/BF16)!
        eff_accum = self.last_sparse_logit_accum_dtype if logit_accum_dtype is None else logit_accum_dtype
        if eff_accum == "unknown":
            eff_accum = "float64" if dt == torch.float64 else "float32"
        if q_scaled is not None:
            q_max_f = float(safe_l2_norm_upper(q_scaled.detach().to(torch.float64), dim=-1).max().item())
        elif math.isfinite(self.last_q_norm_max):
            q_max_f = self.last_q_norm_max
        else:
            # Conservative kernel-domain ceiling (|q_i| <= 2^20) when called before any query
            q_max_f = math.sqrt(float(self.dk)) * 1048576.0
        k_max_f = self.k_max
        if query_pos is not None:
            q_pos_eff = max(0, int(query_pos))
        elif math.isfinite(self.last_q_norm_max):
            q_pos_eff = self.last_query_pos
        else:
            q_pos_eff = max(self.last_query_pos, self.total_tokens)
        b_max_f = max(self.alibi_slopes_tuple, default=0.0) * float(q_pos_eff)
        logit_slack = _logit_rounding_slack_upper(eff_accum, q_max_f, k_max_f, b_max_f, self.dk, self.dv, n_tok, v_max_f)
        if not math.isfinite(logit_slack):
            return float("nan")
        raw = 2.0 * v_max_f * delta + acc_slack + cast_slack + logit_slack
        return math.nextafter(math.nextafter(raw * (1.0 + 16.0 * EPS64), math.inf), math.inf)

    def block_upper_bounds(self, q_scaled: torch.Tensor, query_pos: int | None = None) -> torch.Tensor:
        if self.n_clusters == 0:
            return q_scaled.new_empty(self.H, 0, dtype=torch.float64)
        require(
            self.box_lo is not None and self.box_hi is not None
            and self.ball_mu is not None and self.ball_rho is not None
            and self.clus_counts is not None and self.pos_max is not None
            and self.pos_clus is not None and self.clus_mask is not None,
            "Cluster cache uninitialized",
        )
        q_pos = max(0, self.total_tokens - 1) if query_pos is None else int(query_pos)
        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)
            q_exp = q64.unsqueeze(1)
            k_corner = torch.where(q_exp >= 0.0, self.box_hi, self.box_lo)
            _, u_box = safe_dot_bounds(q_exp, k_corner, dim=-1)
            _, dot_mu_up = safe_dot_bounds(q_exp, self.ball_mu, dim=-1)
            q_norm_up = safe_l2_norm_upper(q64, dim=-1, keepdim=True)
            rad_term = torch.nextafter(q_norm_up * self.ball_rho, torch.full_like(dot_mu_up, float("inf")))
            u_ball = torch.nextafter(dot_mu_up + rad_term, torch.full_like(dot_mu_up, float("inf")))
            u_dot = torch.minimum(u_box, u_ball)
            # Optional pluggable WD-CSD Kubo-Ando congruence bound WITH exact inverse-residual compensation!
            # P0.1: Only apply WD-CSD congruence when calibrated strictly on past keys (wd_calibrated_max_pos <= q_pos)!
            if (
                self.wd_L_q is not None and self.wd_L_q_norm is not None
                and self.wd_inv_res_up is not None and self.wd_rho is not None
                and self.wd_calibrated_max_pos <= q_pos
            ):
                pos_inf_d = torch.full_like(dot_mu_up, float("inf"))
                q_wd = torch.einsum("hd,hde->he", q64, self.wd_L_q)
                q_wd_pad = (8.0 * float(self.dk) * EPS64) * q_norm_up * self.wd_L_q_norm.unsqueeze(-1) + float(self.dk) * TINY64
                q_wd_norm_up = torch.nextafter(safe_l2_norm_upper(q_wd, dim=-1, keepdim=True) + q_wd_pad, torch.full_like(q_norm_up, float("inf")))
                rad_wd = torch.nextafter(q_wd_norm_up * self.wd_rho, pos_inf_d)
                inv_res_term = torch.nextafter(
                    torch.nextafter(self.wd_inv_res_up.unsqueeze(-1) * q_norm_up, pos_inf_d) * self.ball_rho,
                    pos_inf_d,
                )
                rad_wd_total = torch.nextafter(rad_wd + inv_res_term, pos_inf_d)
                u_wd = torch.nextafter(dot_mu_up + rad_wd_total, pos_inf_d)
                u_dot = torch.minimum(u_dot, u_wd)
            # P0.1: ONLY strictly completed past clusters (pos_max <= query_pos) may use enclosures!
            # Partial/future clusters NEVER leak future keys through centroids or radii!
            completed = (self.clus_counts > 0.0) & (self.pos_max <= float(q_pos))
            pos_max_safe = torch.where(completed, self.pos_max, torch.zeros_like(self.pos_max))
            bias_up = _alibi_bias_upper_fp64(self.alibi_slopes, q_pos, pos_max_safe)
            pos_inf = torch.full_like(u_dot, float("inf"))
            ub = torch.nextafter(u_dot + bias_up, pos_inf)
            bad = (~torch.isfinite(u_dot)) | (~torch.isfinite(bias_up)) | (~torch.isfinite(ub))
            ub = torch.where(bad, pos_inf, ub)
            return torch.where(completed, ub, torch.full_like(ub, float("-inf")))

    def _base_kv_and_bias_fp64(self, query_pos: int) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        kn = self.k_null.to(torch.float64).unsqueeze(1)
        vn = self.v_null.to(torch.float64).unsqueeze(1)
        bn = torch.zeros(self.H, 1, dtype=torch.float64, device=self.device)
        if not self.tail_k:
            return kn, vn, bn
        tk = torch.stack(self.tail_k, dim=1).to(torch.float64)
        tv = torch.stack(self.tail_v, dim=1).to(torch.float64)
        tpos = self._tail_pos_tensor().unsqueeze(0).expand(self.H, -1)
        tb_raw = -self.alibi_slopes.unsqueeze(1) * (float(query_pos) - tpos)
        tb = torch.where(tpos <= float(query_pos), tb_raw, torch.full_like(tb_raw, float("-inf")))
        return torch.cat((kn, tk), dim=1), torch.cat((vn, tv), dim=1), torch.cat((bn, tb), dim=1)

    def query(
        self,
        q_scaled: torch.Tensor,
        delta: float = 0.0,
        min_keep_clusters: int = 2,
        query_pos: int | None = None,
        sync_telemetry: bool = True,
        sparse_backend: str = "ref",
    ) -> torch.Tensor:
        out_dtype = q_scaled.dtype
        self.last_out_dtype = out_dtype
        q_pos = max(0, self.total_tokens - 1) if query_pos is None else int(query_pos)
        self.last_query_pos = q_pos
        # B4 + R2-7 exact causal-token denominator (excludes synthetic unprunable null anchor slot)
        self.last_total_causal_tokens = self.H * self.total_tokens
        require(sparse_backend in ("ref", "auto", "triton"), f"Unknown sparse_backend: {sparse_backend}")

        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)
            # P0.2: Lazy zero-sync tracking of query norm upper bound so default certified_error_bound() is always sound!
            self._last_q_norm_t = safe_l2_norm_upper(q64, dim=-1).max()
            if sync_telemetry:
                self._last_q_norm_val = float(self._last_q_norm_t.item())
                self._last_q_norm_dirty = False
            else:
                self._last_q_norm_dirty = True
            base_k64, base_v64, base_b64 = self._base_kv_and_bias_fp64(q_pos)
            # R5 P1.2 + R6 P1.1 + R7 P0.2/P1.3 + R8 P1.2: Zero-sync finiteness + exact |q|, |k|, |v| <= 2^20 domain!
            q_bad_h = (~torch.isfinite(q64)).any(dim=-1) | (q64.abs() > MAX_CERTIFIED_Q_ABS).any(dim=-1)
            kv_fin_t = (
                torch.isfinite(self._v_max_t)
                & torch.isfinite(self._k_max_t)
                & self._v_dom_ok_t
                & self._k_dom_ok_t
                & torch.isfinite(base_v64).all()
                & (base_v64.abs() <= MAX_CERTIFIED_V_ABS).all()
                & torch.isfinite(base_k64).all()
                & (base_k64.abs() <= MAX_CERTIFIED_K_ABS).all()
            )
            def _poison_q_oob(y_res: torch.Tensor) -> torch.Tensor:
                return torch.where(q_bad_h.unsqueeze(-1), torch.full_like(y_res, float("nan")), y_res)

            if self.n_clusters == 0 or self.k_clus is None or self.v_clus is None or self.clus_mask is None or self.clus_counts is None or self.pos_clus is None:
                self.last_pruned_tokens = 0
                self.last_pruned_clusters = 0
                self.last_total_clusters = 0
                self.last_cert_ok_t = kv_fin_t & (~q_bad_h.any())
                self.last_cert_ok = bool(self.last_cert_ok_t.item()) if sync_telemetry else True
                self.last_pruned_tokens_t = self._zero_f64_t
                self.last_pruned_clusters_t = self._zero_i64_t
                self.last_kept_cluster_mask = None
                self.last_ub = None
                self.last_m_lb = None
                self.last_m_lb_cluster_mask = None
                self.last_sparse_backend_used = "python_ref_fp64"
                self.last_sparse_logit_accum_dtype = "float64"
                sc = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1) + base_b64
                return _poison_q_oob((F.softmax(sc, dim=-1).unsqueeze(1) @ base_v64).squeeze(1).to(out_dtype))

            kc, vc, pc, mk, cnt = self.k_clus, self.v_clus, self.pos_clus, self.clus_mask, self.clus_counts
            C, M = kc.shape[1], kc.shape[2]
            nonempty = cnt > 0.0
            # P0.1: Zero-host-sync check for historical query_pos < max_clustered_pos.
            # On normal streaming decode (q_pos >= max_clustered_pos), EVERY cluster is strictly completed past!
            # On arbitrary historical query_pos, ONLY strictly completed clusters (pos_max <= q_pos) are screened;
            # any partial cluster (pos_min <= q_pos < pos_max) has its causal tokens evaluated directly via exact local attention!
            has_partial_path = (q_pos < self.max_clustered_pos)
            if has_partial_path:
                require(self.pos_max is not None and self.pos_min is not None, "Cluster pos bounds missing")
                causal_mk = mk & (pc <= float(q_pos))
                completed = nonempty & (self.pos_max <= float(q_pos))
                # P0.1: Non-chronological k-means partitioned keys 0..T-1 globally (including future keys > q_pos).
                # When queried at a historical position q_pos < max_clustered_pos, evaluate exact causal attention
                # in canonical token-position order so future keys have bit-exact 0.0 effect (even with WD-CSD)!
                if not self._is_chronological:
                    self.last_kept_cluster_mask = completed.clone()
                    self.last_ub = None
                    self.last_m_lb = None
                    self.last_m_lb_cluster_mask = None
                    self.last_cert_ok_t = kv_fin_t & (~q_bad_h.any())
                    self.last_pruned_tokens_t = self._zero_f64_t
                    self.last_pruned_clusters_t = self._zero_i64_t
                    self.last_sparse_backend_used = "python_ref_fp64"
                    self.last_sparse_logit_accum_dtype = "float64"
                    if sync_telemetry:
                        self.last_cert_ok = bool(self.last_cert_ok_t.item())
                        self.last_pruned_tokens = 0
                        self.last_pruned_clusters = 0
                        self.last_total_clusters = int(completed.sum().item())
                    out_heads = []
                    for h in range(self.H):
                        cm_h = causal_mk[h].reshape(-1)
                        k_h = kc[h].reshape(-1, self.dk)[cm_h]
                        v_h = vc[h].reshape(-1, self.dv)[cm_h]
                        p_h = pc[h].reshape(-1)[cm_h]
                        if p_h.numel() > 0:
                            ord_p = torch.argsort(p_h, stable=True)
                            k_h, v_h, p_h = k_h[ord_p], v_h[ord_p], p_h[ord_p]
                            b_h = -self.alibi_slopes[h] * (float(q_pos) - p_h)
                            ka = torch.cat((base_k64[h], k_h), dim=0)
                            va = torch.cat((base_v64[h], v_h), dim=0)
                            ba = torch.cat((base_b64[h], b_h), dim=0)
                        else:
                            ka, va, ba = base_k64[h], base_v64[h], base_b64[h]
                        sc_h = (q64[h : h + 1] @ ka.transpose(-1, -2)).squeeze(0) + ba
                        out_heads.append((F.softmax(sc_h, dim=-1).unsqueeze(0) @ va).squeeze(0))
                    return _poison_q_oob(torch.stack(out_heads, dim=0).to(out_dtype))
                partial_active = nonempty & (self.pos_min <= float(q_pos)) & (self.pos_max > float(q_pos))
                part_tok_mask = causal_mk & partial_active.unsqueeze(-1)  # (H, C, M)
                part_any = bool(part_tok_mask.any().item())
                if part_any:
                    part_flat_m = part_tok_mask.reshape(self.H, C * M)
                    part_k = torch.where(part_flat_m.unsqueeze(-1), kc.reshape(self.H, C * M, self.dk), torch.zeros(self.H, C * M, self.dk, dtype=torch.float64, device=self.device))
                    part_v = torch.where(part_flat_m.unsqueeze(-1), vc.reshape(self.H, C * M, self.dv), torch.zeros(self.H, C * M, self.dv, dtype=torch.float64, device=self.device))
                    part_p = pc.reshape(self.H, C * M)
                    part_b_raw = -self.alibi_slopes.unsqueeze(1) * (float(q_pos) - part_p)
                    part_b = torch.where(part_flat_m, part_b_raw, torch.full_like(part_b_raw, float("-inf")))
                    # Compact to only columns with at least one valid partial token across heads
                    col_keep = part_flat_m.any(dim=0)
                    base_k64 = torch.cat((base_k64, part_k[:, col_keep, :]), dim=1)
                    base_v64 = torch.cat((base_v64, part_v[:, col_keep, :]), dim=1)
                    base_b64 = torch.cat((base_b64, part_b[:, col_keep]), dim=1)
                eff_clus_mk = mk & completed.unsqueeze(-1)
                clus_b64 = torch.where(eff_clus_mk, -self.alibi_slopes.view(self.H, 1, 1) * (float(q_pos) - pc), torch.full_like(pc, float("-inf")))
                base_causal = torch.isfinite(base_b64)
            else:
                completed = nonempty
                eff_clus_mk = mk
                clus_b64 = -self.alibi_slopes.view(self.H, 1, 1) * (float(q_pos) - pc)
                base_causal = torch.isfinite(base_b64)

            if delta <= 0.0 or C <= min_keep_clusters:
                self.last_kept_cluster_mask = completed.clone()
                self.last_ub = None
                self.last_m_lb = None
                self.last_m_lb_cluster_mask = None
                self.last_cert_ok_t = kv_fin_t & (~q_bad_h.any())
                self.last_pruned_tokens_t = self._zero_f64_t
                self.last_pruned_clusters_t = self._zero_i64_t
                self.last_sparse_backend_used = "python_ref_fp64"
                self.last_sparse_logit_accum_dtype = "float64"
                if sync_telemetry:
                    self.last_cert_ok = bool(self.last_cert_ok_t.item())
                    self.last_pruned_tokens = 0
                    self.last_pruned_clusters = 0
                    self.last_total_clusters = int(completed.sum().item())
                return _poison_q_oob(_indep_exact_attn_fp64(q64, base_k64, base_v64, base_b64, kc, vc, eff_clus_mk, clus_b64).to(out_dtype))

            ub = self.block_upper_bounds(q64, query_pos=q_pos)
            self.last_ub = ub
            ub_bad = (completed & (~torch.isfinite(ub))).any(dim=-1)
            q_bad = q_bad_h
            safe_ub = torch.where(completed & (~ub_bad.unsqueeze(-1)), ub, torch.full_like(ub, float("-inf")))
            ub_sorted, order = safe_ub.sort(dim=-1, descending=True, stable=True)
            cnt_sorted = cnt.gather(1, order)
            comp_sorted = completed.gather(1, order)

            k_min = min(min_keep_clusters, C)
            top_ord = order[:, :k_min]
            idx_k = top_ord.unsqueeze(-1).unsqueeze(-1).expand(self.H, k_min, M, self.dk)
            idx_m = top_ord.unsqueeze(-1).expand(self.H, k_min, M)
            top_k = kc.gather(1, idx_k).reshape(self.H, k_min * M, self.dk)
            top_m = eff_clus_mk.gather(1, idx_m).reshape(self.H, k_min * M)
            top_p = pc.gather(1, idx_m).reshape(self.H, k_min * M)

            base_d_lo, _ = safe_dot_bounds(q64.unsqueeze(1), base_k64, dim=-1)
            base_b_lo = torch.where(base_causal, torch.nextafter(base_b64, torch.full_like(base_b64, float("-inf"))), torch.full_like(base_b64, float("-inf")))
            base_sc_lo = torch.nextafter(base_d_lo + base_b_lo, torch.full_like(base_d_lo, float("-inf")))

            top_d_lo, _ = safe_dot_bounds(q64.unsqueeze(1), top_k, dim=-1)
            top_b_lo = _alibi_bias_lower_fp64(self.alibi_slopes, q_pos, top_p)
            top_sc_lo = torch.nextafter(top_d_lo + top_b_lo, torch.full_like(top_d_lo, float("-inf")))

            ret_sc_lo = torch.cat((base_sc_lo, top_sc_lo), dim=-1)
            ret_mask = torch.cat((base_causal, top_m), dim=-1)
            m_lb = _indep_logsumexp_lower_fp64(ret_sc_lo, ret_mask)
            self.last_m_lb = m_lb

            top_mask_orig = torch.zeros(self.H, C, dtype=torch.bool, device=self.device)
            top_mask_orig.scatter_(1, top_ord, torch.ones(self.H, k_min, dtype=torch.bool, device=self.device))
            self.last_m_lb_cluster_mask = top_mask_orig & completed

            # Log-domain suffix upper bound (R2-3) strictly over completed clusters
            ld = math.log(delta)
            log_delta_lo = math.nextafter(math.nextafter(ld - 8.0 * EPS64 * (abs(ld) + 1.0), -math.inf), -math.inf)
            pos_inf_c = torch.full((self.H, C), float("inf"), dtype=torch.float64, device=self.device)
            lc = torch.log(cnt_sorted.clamp_min(1.0))
            lc_up = torch.nextafter(lc * (1.0 + 4.0 * EPS64) + 4.0 * EPS64, pos_inf_c)
            raw_l = lc_up + (ub_sorted - m_lb)
            pad_l = 8.0 * EPS64 * (lc_up.abs() + ub_sorted.abs() + m_lb.abs() + 1.0)
            l_up = torch.nextafter(torch.nextafter(raw_l + pad_l, pos_inf_c), pos_inf_c)
            l_up = torch.where(comp_sorted, l_up, torch.full_like(l_up, float("-inf")))

            idx_c = torch.arange(C, device=self.device)
            suf_tri = idx_c.unsqueeze(0) >= idx_c.unsqueeze(1)
            valid_s = suf_tri.unsqueeze(0) & comp_sorted.unsqueeze(1)
            has_s = valid_s.any(dim=-1)
            l_mat = torch.where(valid_s, l_up.unsqueeze(1), torch.full((self.H, C, C), float("-inf"), dtype=torch.float64, device=self.device))
            l_max = l_mat.amax(dim=-1, keepdim=True)
            any_nan_s = torch.where(valid_s, torch.isnan(l_mat), torch.zeros_like(valid_s)).any(dim=-1)
            any_inf_s = torch.where(valid_s, l_mat == float("inf"), torch.zeros_like(valid_s)).any(dim=-1)
            shift_s = torch.where(valid_s & (~any_nan_s.unsqueeze(-1)) & (~any_inf_s.unsqueeze(-1)), l_mat - l_max, torch.full_like(l_mat, -1000.0))
            exp_s = torch.where(valid_s, torch.exp(shift_s.clamp_min(-745.0)) * (1.0 + 8.0 * EPS64) + TINY64, torch.zeros_like(l_mat))
            gam_c = (float(C + 4) * EPS64) / max(1e-12, 1.0 - float(C + 4) * EPS64)
            sum_s = exp_s.sum(dim=-1) * (1.0 + 2.0 * gam_c)
            ls_s = torch.log(sum_s.clamp_min(TINY64))
            ls_s = torch.nextafter(ls_s + 8.0 * EPS64 * (ls_s.abs() + 1.0), pos_inf_c)
            log_suf = l_max.squeeze(-1) + ls_s
            log_suf = torch.nextafter(log_suf + 4.0 * EPS64 * (log_suf.abs() + 1.0), pos_inf_c)
            log_suf = torch.where(has_s, log_suf, torch.full_like(log_suf, float("-inf")))
            log_suf = torch.where(any_nan_s | any_inf_s, pos_inf_c, log_suf)

            can_drop_sorted = (idx_c.unsqueeze(0) >= k_min) & comp_sorted & (log_suf <= log_delta_lo)
            head_bad = ub_bad | q_bad | (~torch.isfinite(m_lb.squeeze(-1))) | (~kv_fin_t)
            can_drop_sorted = can_drop_sorted & (~head_bad.unsqueeze(-1))
            keep_sorted = comp_sorted & (~can_drop_sorted)
            kept_mask = torch.zeros(self.H, C, dtype=torch.bool, device=self.device)
            kept_mask.scatter_(1, order, keep_sorted)
            self.last_kept_cluster_mask = kept_mask

            drop_mask = completed & (~kept_mask)
            self.last_pruned_tokens_t = torch.where(drop_mask, cnt, torch.zeros_like(cnt)).sum()
            self.last_pruned_clusters_t = drop_mask.sum()
            self.last_cert_ok_t = ~head_bad.any()
            if sync_telemetry:
                self.last_cert_ok = bool(self.last_cert_ok_t.item())
                self.last_pruned_tokens = int(round(float(self.last_pruned_tokens_t.item())))
                self.last_pruned_clusters = int(self.last_pruned_clusters_t.item())
                self.last_total_clusters = int(completed.sum().item())

            # Fused BF16 sparse-gather decode hook (Astra's fused_sparse_gather_attn._preselected;
            # preserves FP32 ALiBi biases so d=512/514 never collides in BF16, fails closed when triton requested!)
            if sparse_backend in ("triton", "auto"):
                sg_fn = _SPARSE_GATHER_OVERRIDE
                is_override = sg_fn is not None
                if sg_fn is None and q_scaled.device.type == "cuda":
                    sg_fn = _try_load_sibling_kernel(
                        "fused_sparse_gather_attn.py",
                        ("fused_sparse_gather_attn", "sparse_gather_clustered_attn"),
                    )
                if sg_fn is not None:
                    # P0.3 + P1.1: Promote losslessly to higher of (work_dtype, out_dtype) and attest EXACT requested accum dtype!
                    sg_dtype = torch.promote_types(self.work_dtype, out_dtype)
                    req_accum = "float64" if sg_dtype == torch.float64 else "float32"
                    bias_dtype = torch.float64 if req_accum == "float64" else torch.float32
                    self.last_sparse_backend_used = "triton_fused_override" if is_override else "triton_fused_sparse_gather"
                    self.last_sparse_logit_accum_dtype = req_accum
                    # P1.5: Reuse pre-cast contiguous cluster KV (zero per-step O(T) recast!)
                    kc_w = self.k_clus_work if (self.k_clus_work is not None and self.k_clus_work.dtype == sg_dtype) else kc.to(sg_dtype).contiguous()
                    vc_w = self.v_clus_work if (self.v_clus_work is not None and self.v_clus_work.dtype == sg_dtype) else vc.to(sg_dtype).contiguous()
                    y_sg = sg_fn(
                        q_scaled.to(sg_dtype).contiguous(),
                        k_clus=kc_w,
                        v_clus=vc_w,
                        clus_mask=eff_clus_mk.contiguous(),
                        kept_cluster_mask=kept_mask.contiguous(),
                        k_base=base_k64.to(sg_dtype).contiguous(),
                        v_base=base_v64.to(sg_dtype).contiguous(),
                        base_bias=base_b64.to(bias_dtype).contiguous(),
                        clus_bias=clus_b64.to(bias_dtype).contiguous(),
                        logit_accum_dtype=req_accum,
                    )
                    return _poison_q_oob(y_sg if y_sg.dtype == out_dtype else y_sg.to(out_dtype))
                require(
                    sparse_backend != "triton",
                    "sparse_backend='triton' requested, but fused_sparse_gather_attn kernel is unavailable (no silent fallback)",
                )

            self.last_sparse_backend_used = "python_ref_fp64"
            self.last_sparse_logit_accum_dtype = "float64"
            kept_tok_mask = eff_clus_mk & kept_mask.unsqueeze(-1)
            sc_b = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1) + base_b64
            sc_c = ((q64.unsqueeze(1) @ kc.reshape(self.H, C * M, self.dk).transpose(-1, -2)).squeeze(1) + clus_b64.reshape(self.H, C * M)).masked_fill(
                ~kept_tok_mask.reshape(self.H, C * M), float("-inf")
            )
            probs = F.softmax(torch.cat((sc_b, sc_c), dim=-1), dim=-1)
            nb = base_k64.shape[1]
            y64 = (probs[:, :nb].unsqueeze(1) @ base_v64).squeeze(1) + (probs[:, nb:].unsqueeze(1) @ vc.reshape(self.H, C * M, self.dv)).squeeze(1)
            return _poison_q_oob(y64.to(out_dtype))

    def verify_query_certificate(
        self,
        q_scaled: torch.Tensor,
        y_sparse: torch.Tensor,
        delta: float,
        query_pos: int | None = None,
    ) -> tuple[bool, float]:
        """100%-standalone R2-4 certificate verifier (checks ALiBi + NoPE bounds, zero shared helpers)."""
        q_pos = self.last_query_pos if query_pos is None else int(query_pos)
        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)
            base_k64, base_v64, base_b64 = self._base_kv_and_bias_fp64(q_pos)
            if not (
                bool(torch.isfinite(q64).all().item())
                and bool((q64.abs() <= MAX_CERTIFIED_Q_ABS).all().item())
                and bool(torch.isfinite(base_k64).all().item())
                and bool((base_k64.abs() <= MAX_CERTIFIED_K_ABS).all().item())
                and bool(torch.isfinite(base_v64).all().item())
                and bool((base_v64.abs() <= MAX_CERTIFIED_V_ABS).all().item())
                and bool(torch.isfinite(y_sparse).all().item())
            ):
                return False, float("inf")
            kc, vc, pc, mk, cnt = self.k_clus, self.v_clus, self.pos_clus, self.clus_mask, self.clus_counts
            if kc is not None:
                if vc is None or pc is None or mk is None or cnt is None or self.last_kept_cluster_mask is None:
                    return False, float("inf")
                C, M = kc.shape[1], kc.shape[2]
                if tuple(self.last_kept_cluster_mask.shape) != (self.H, C):
                    return False, float("inf")
                if (
                    bool((mk.unsqueeze(-1) & (~torch.isfinite(kc))).any().item())
                    or bool((mk.unsqueeze(-1) & (kc.abs() > MAX_CERTIFIED_K_ABS)).any().item())
                    or bool((mk.unsqueeze(-1) & (~torch.isfinite(vc))).any().item())
                    or bool((mk.unsqueeze(-1) & (vc.abs() > MAX_CERTIFIED_V_ABS)).any().item())
                ):
                    return False, float("inf")
                cnt_indep = mk.to(torch.float64).sum(dim=-1)
                if not bool((cnt == cnt_indep).all().item()):
                    return False, float("inf")
                if not bool((cnt_indep.sum(dim=-1) == float(self.clustered_tokens)).all().item()):
                    return False, float("inf")
                nonempty = cnt_indep > 0.0
                pc_max_indep = torch.where(mk, pc, torch.full_like(pc, float("-inf"))).amax(dim=-1)
                pc_min_indep = torch.where(mk, pc, torch.full_like(pc, float("inf"))).amin(dim=-1)
                completed = nonempty & (pc_max_indep <= float(q_pos))
                partial_active = nonempty & (pc_min_indep <= float(q_pos)) & (pc_max_indep > float(q_pos))
                drop_mask = completed & (~self.last_kept_cluster_mask)
                exp_pruned = torch.where(drop_mask, cnt_indep, torch.zeros_like(cnt_indep)).sum()
                exp_pruned_c = int(drop_mask.sum().item())
                if not (
                    bool(torch.isfinite(self.last_pruned_tokens_t).item())
                    and float(self.last_pruned_tokens_t.item()) == float(exp_pruned.item())
                    and int(self.last_pruned_clusters_t.item()) == exp_pruned_c
                ):
                    return False, float("inf")

                causal_mk = mk & (pc <= float(q_pos))
                clus_b64_raw = -self.alibi_slopes.view(self.H, 1, 1) * (float(q_pos) - pc)
                clus_b64 = torch.where(causal_mk, clus_b64_raw, torch.full_like(pc, float("-inf")))
                base_causal = torch.isfinite(base_b64)
                if self.last_ub is None:
                    if bool(drop_mask.any().item()):
                        return False, float("inf")
                else:
                    if tuple(self.last_ub.shape) != (self.H, C):
                        return False, float("inf")
                    _, exact_dot_up = _indep_dot_bounds_fp64(q64[:, None, None, :], kc)
                    bias_tok_up = _alibi_bias_upper_fp64(self.alibi_slopes, q_pos, pc)
                    exact_sc_up = torch.nextafter(exact_dot_up + bias_tok_up, torch.full_like(exact_dot_up, float("inf")))
                    comp_mk = mk & completed.unsqueeze(-1)
                    if bool((comp_mk & (~torch.isfinite(exact_sc_up))).any().item()):
                        return False, float("inf")
                    max_tok_up = exact_sc_up.masked_fill(~comp_mk, float("-inf")).amax(dim=-1)
                    if bool((completed & ((~torch.isfinite(max_tok_up)) | (~torch.isfinite(self.last_ub)) | (self.last_ub < max_tok_up))).any().item()):
                        return False, float("inf")
                    if bool(((~completed) & (self.last_ub != float("-inf"))).any().item()):
                        return False, float("inf")

                    if self.last_m_lb is None or self.last_m_lb_cluster_mask is None:
                        return False, float("inf")
                    if not bool(torch.isfinite(self.last_m_lb).all().item()):
                        return False, float("inf")
                    if bool((self.last_m_lb_cluster_mask & (~self.last_kept_cluster_mask)).any().item()):
                        return False, float("inf")
                    # P0.4: Verify m_lb <= exact FP64 logsumexp of retained scores (avoids 8.88e-16 reduction-order false rejects!)
                    base_sc_ex = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1) + base_b64
                    clus_sc_ex = (q64.unsqueeze(1) @ kc.reshape(self.H, C * M, self.dk).transpose(-1, -2)).squeeze(1) + clus_b64.reshape(self.H, C * M)
                    m_base = base_causal
                    part_causal = (causal_mk & partial_active.unsqueeze(-1)).reshape(self.H, C * M)
                    m_top = ((comp_mk & self.last_m_lb_cluster_mask.unsqueeze(-1)).reshape(self.H, C * M)) | part_causal
                    m_kept = ((comp_mk & self.last_kept_cluster_mask.unsqueeze(-1)).reshape(self.H, C * M)) | part_causal
                    lse_top_ex = _indep_logsumexp_exact_fp64(torch.cat((base_sc_ex, clus_sc_ex), dim=-1), torch.cat((m_base, m_top), dim=-1))
                    lse_kept_ex = _indep_logsumexp_exact_fp64(torch.cat((base_sc_ex, clus_sc_ex), dim=-1), torch.cat((m_base, m_kept), dim=-1))
                    if bool((~torch.isfinite(lse_top_ex)).any().item()) or bool((~torch.isfinite(lse_kept_ex)).any().item()):
                        return False, float("inf")
                    if bool((self.last_m_lb > torch.maximum(lse_top_ex, lse_kept_ex)).any().item()):
                        return False, float("inf")

                    if bool(drop_mask.any().item()):
                        if not (math.isfinite(delta) and delta > 0.0):
                            return False, float("inf")
                        ld = math.log(delta)
                        ld_lo = math.nextafter(math.nextafter(ld - 8.0 * EPS64 * (abs(ld) + 1.0), -math.inf), -math.inf)
                        log_drop = _indep_log_suffix_upper_fp64(self.last_ub, cnt_indep, self.last_m_lb, drop_mask)
                        if bool((log_drop > ld_lo).any().item()):
                            return False, float("inf")
            else:
                causal_mk = None
                clus_b64 = None
                base_causal = torch.isfinite(base_b64)

            y_exact = _indep_exact_attn_fp64(q64, base_k64, base_v64, base_b64, kc, vc, causal_mk, clus_b64)
            v_norms_b = safe_l2_norm_upper(base_v64, dim=-1)
            v_max_indep = float(torch.where(base_causal, v_norms_b, torch.zeros_like(v_norms_b)).max().item()) if v_norms_b.numel() > 0 else 0.0
            k_norms_b = safe_l2_norm_upper(base_k64, dim=-1)
            k_max_indep = float(torch.where(base_causal, k_norms_b, torch.zeros_like(k_norms_b)).max().item()) if k_norms_b.numel() > 0 else 0.0
            b_max_indep = float(torch.where(base_causal, base_b64.abs(), torch.zeros_like(base_b64)).max().item()) if base_b64.numel() > 0 else 0.0
            if vc is not None and kc is not None and causal_mk is not None and clus_b64 is not None and bool(causal_mk.any().item()):
                v_norms_c = safe_l2_norm_upper(vc, dim=-1)
                v_max_indep = max(v_max_indep, float(torch.where(causal_mk, v_norms_c, torch.zeros_like(v_norms_c)).max().item()))
                k_norms_c = safe_l2_norm_upper(kc, dim=-1)
                k_max_indep = max(k_max_indep, float(torch.where(causal_mk, k_norms_c, torch.zeros_like(k_norms_c)).max().item()))
                b_max_indep = max(b_max_indep, float(torch.where(causal_mk, clus_b64.abs(), torch.zeros_like(clus_b64)).max().item()))
            if not (math.isfinite(v_max_indep) and math.isfinite(k_max_indep) and math.isfinite(b_max_indep) and math.isfinite(delta) and 0.0 <= delta <= 1.0):
                return False, float("inf")
            n_tok = max(1, int(base_causal[0].sum().item()) + (int(causal_mk[0].sum().item()) if (causal_mk is not None and self.H > 0) else 0))
            if float(n_tok) * EPS64 >= 0.01:
                return False, float("inf")
            gam_n = (float(n_tok) * EPS64) / (1.0 - float(n_tok) * EPS64)
            f_out = torch.finfo(y_sparse.dtype)
            sdv = math.nextafter(math.sqrt(float(self.dv)), math.inf)
            acc = (32.0 * float(self.dk + self.dv) * EPS64 + 16.0 * gam_n * sdv) * v_max_indep + sdv * TINY64
            cst = (0.5 * float(f_out.eps) * sdv * v_max_indep + sdv * float(f_out.tiny)) if y_sparse.dtype != torch.float64 else 0.0
            # R5 P0.2: Include universal Higham dot+ALiBi logit rounding slack for ALL accum dtypes (FP64/FP32/BF16)!
            q_max_indep = float(safe_l2_norm_upper(q64, dim=-1).max().item())
            eff_v_accum = self.last_sparse_logit_accum_dtype
            if eff_v_accum == "unknown":
                eff_v_accum = "float64" if y_sparse.dtype == torch.float64 else "float32"
            logit_slack = _logit_rounding_slack_upper(eff_v_accum, q_max_indep, k_max_indep, b_max_indep, self.dk, self.dv, n_tok, v_max_indep)
            if not math.isfinite(logit_slack):
                return False, float("inf")
            bnd = math.nextafter(math.nextafter((2.0 * v_max_indep * delta + acc + cst + logit_slack) * (1.0 + 16.0 * EPS64), math.inf), math.inf)
            # R6 P0.2: Underflow/overflow-safe scaled L2 norm (prevents 1e-200^2 -> 0.0 underflow false PASS!)
            err = float(safe_l2_norm_upper(y_sparse.to(torch.float64) - y_exact, dim=-1).max().item())
            if not (math.isfinite(err) and math.isfinite(bnd) and bnd >= 0.0):
                return False, float("inf")
            ratio = (err / bnd) if bnd > 0.0 else (0.0 if err == 0.0 else float("inf"))
            return (err <= bnd), ratio


# ---------------------------------------------------------------------------
# 3. FC-Static-Deep v3 Model (4L Conv4+HD + 1 Hybrid ALiBi/NoPE + Conv2-K Attn @ L=3)
# ---------------------------------------------------------------------------


@dataclass
class FCStaticDeepV3Config:
    vocab_size: int = 256
    d_model: int = 128
    n_layers: int = 4
    conv_kernel: int = 4
    hd_heads: int = 4
    hd_head_dim: int = 32
    hd_backend: str = "ref"
    attn_layer: int = 3
    attn_heads: int = 4
    attn_head_dim: int = 32
    init_log_temp: float = 0.0
    max_ent_reg_coef: float = 0.005
    ent_warmup_frac: float = 0.70
    alibi_slopes: tuple[float, ...] = (0.0625, 0.015625, 0.0, 0.0)
    use_k_conv2: bool = True
    mlp_hidden: int = 368
    mlp_hidden_last: int = 357
    n_clusters: int = 128
    prune_auto_gate: float = 0.96
    norm_style: str = "pre_norm"
    embed_init_std: float = 1.0


class HouseholderDeltaLayerV3(nn.Module):
    def __init__(self, d_model: int, n_heads: int = 4, head_dim: int = 32, backend: str = "ref"):
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = head_dim
        self.backend = backend
        self.sd = n_heads * head_dim
        self.in_qkv = nn.Linear(d_model, 3 * self.sd, bias=False)
        self.in_ba = nn.Linear(d_model, 2 * n_heads, bias=False)
        self.dt_bias = nn.Parameter(torch.full((n_heads,), -2.5))
        self.A_log = nn.Parameter(torch.zeros(n_heads))
        self.norm = RMSNorm(head_dim)
        self.out_proj = nn.Linear(self.sd, d_model, bias=False)
        self.last_hd_backend_used: str = "uninitialized"
        self.last_hd_chunk_size: int = 32
        self.last_hd_accum_dtype: str = "float32"

    def forward(self, x: torch.Tensor, initial_state: torch.Tensor | None = None, return_state: bool = False):
        B, T, _ = x.shape
        q, k, v = self.in_qkv(x).chunk(3, dim=-1)
        q = q.view(B, T, self.n_heads, self.head_dim)
        k = k.view(B, T, self.n_heads, self.head_dim)
        v = v.view(B, T, self.n_heads, self.head_dim)
        b_raw, a_raw = self.in_ba(x).chunk(2, dim=-1)
        work_dtype = torch.float64 if x.dtype == torch.float64 else torch.float32
        with torch.amp.autocast(device_type=x.device.type, enabled=False):
            beta = 2.0 * torch.sigmoid(b_raw.to(work_dtype))
            g = -self.A_log.to(work_dtype).exp() * F.softplus(a_raw.to(work_dtype) + self.dt_bias.to(work_dtype))
        y, state = chunk_householder_delta(
            q, k, v, g=g, beta=beta, chunk_size=32,
            initial_state=initial_state, output_final_state=return_state,
            backend=self.backend,
        )
        self.last_hd_backend_used = get_last_hd_backend_used()
        self.last_hd_chunk_size = 32
        self.last_hd_accum_dtype = "float64" if x.dtype == torch.float64 else "float32"
        out = self.out_proj(self.norm(y).reshape(B, T, self.sd))
        return (out, state) if return_state else out

    def step(self, x_t: torch.Tensor, state: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        q, k, v = self.in_qkv(x_t).chunk(3, dim=-1)
        q = q.view(1, self.n_heads, self.head_dim)
        k = k.view(1, self.n_heads, self.head_dim)
        v = v.view(1, self.n_heads, self.head_dim)
        b_raw, a_raw = self.in_ba(x_t).chunk(2, dim=-1)
        work_dtype = torch.float64 if x_t.dtype == torch.float64 else torch.float32
        with torch.amp.autocast(device_type=x_t.device.type, enabled=False):
            beta = 2.0 * torch.sigmoid(b_raw.to(work_dtype)).view(1, self.n_heads)
            g = (-self.A_log.to(work_dtype).exp() * F.softplus(a_raw.to(work_dtype) + self.dt_bias.to(work_dtype))).view(1, self.n_heads)
        y, new_state = step_gated_delta_rule(q, k, v, g, beta, state)
        return self.out_proj(self.norm(y).reshape(self.sd)), new_state


class MultiHeadHybridAttentionV3(nn.Module):
    """Single-layer L=3 Hybrid Attention: 2-ALiBi + 2-NoPE heads, optional causal Conv2 key-shift, warm QK-Norm."""

    def __init__(
        self,
        d_model: int,
        n_heads: int = 4,
        head_dim: int = 32,
        init_log_temp: float = 0.0,
        alibi_slopes: tuple[float, ...] = (0.0625, 0.015625, 0.0, 0.0),
        use_k_conv2: bool = True,
    ):
        super().__init__()
        require(len(alibi_slopes) == n_heads, f"Expected {n_heads} slopes, got {len(alibi_slopes)}")
        self.n_heads = n_heads
        self.head_dim = head_dim
        self.use_k_conv2 = bool(use_k_conv2)
        self.alibi_slopes_tuple = tuple(float(s) for s in alibi_slopes)
        self.induction_head = 2
        require(n_heads == 4 and self.alibi_slopes_tuple[2] == 0.0, "H2 must be NoPE")
        self.last_train_backend = "uninitialized"
        self._train_bias = None
        self.has_alibi = any(s > 0.0 for s in self.alibi_slopes_tuple)
        self.register_buffer("alibi_slopes", torch.tensor(self.alibi_slopes_tuple, dtype=torch.float32), persistent=False)

        self.q_proj = nn.Linear(d_model, n_heads * head_dim, bias=False)
        self.k_proj = nn.Linear(d_model, n_heads * head_dim, bias=False)
        self.v_proj = nn.Linear(d_model, n_heads * head_dim, bias=False)
        self.k_conv2 = nn.Conv1d(n_heads * head_dim, n_heads * head_dim, kernel_size=2, groups=n_heads * head_dim, bias=False) if self.use_k_conv2 else None
        self.q_norm = RMSNorm(head_dim)
        self.k_norm = RMSNorm(head_dim)
        self.log_temp = nn.Parameter(torch.full((n_heads,), float(init_log_temp)))
        self.k_null = nn.Parameter(torch.randn(n_heads, head_dim) * 0.02)
        self.v_null = nn.Parameter(torch.zeros(n_heads, head_dim))
        self.o_proj = nn.Linear(n_heads * head_dim, d_model, bias=False)
        self.last_prefill_q_tail: torch.Tensor | None = None

    def temp_scale(self, dtype: torch.dtype) -> torch.Tensor:
        return (self.log_temp.clamp(-2.0, 3.5).exp() * (self.head_dim ** -0.5)).to(dtype)

    def _build_alibi_additive_mask_tile(
        self, q_start: int, q_end: int, device: torch.device, dtype: torch.dtype
    ) -> torch.Tensor:
        """Exact int64 causal mask + FP32/FP64 ALiBi bias for query tile [q_start, q_end) vs keys [null, 0..q_end-1]."""
        bias_dtype = torch.float64 if dtype == torch.float64 else torch.float32
        q_pos = torch.arange(q_start, q_end, device=device, dtype=torch.int64)
        k_pos = torch.arange(0, q_end, device=device, dtype=torch.int64)
        rel_i = q_pos.unsqueeze(1) - k_pos.unsqueeze(0)  # (Q_tile, q_end)
        causal = rel_i >= 0
        slopes = self.alibi_slopes.to(device=device, dtype=bias_dtype).view(self.n_heads, 1, 1)
        real_bias = torch.where(
            causal.unsqueeze(0),
            -slopes * rel_i.to(bias_dtype).unsqueeze(0),
            torch.full((self.n_heads, q_end - q_start, q_end), float("-inf"), device=device, dtype=bias_dtype),
        )
        null_col = torch.zeros(self.n_heads, q_end - q_start, 1, device=device, dtype=bias_dtype)
        return torch.cat((null_col, real_bias), dim=-1).unsqueeze(0)  # (1, H, Q_tile, q_end + 1)

    def _build_alibi_additive_mask(self, T: int, device: torch.device, dtype: torch.dtype) -> torch.Tensor:
        return self._build_alibi_additive_mask_tile(0, T, device, dtype)

    def forward(
        self,
        x: torch.Tensor,
        compute_entropy: bool = False,
        return_kv: bool = False,
        return_attn_probs: bool = False,
    ):
        B, T, _ = x.shape
        t_scale = self.temp_scale(x.dtype).view(1, self.n_heads, 1, 1)
        q = self.q_norm(self.q_proj(x).view(B, T, self.n_heads, self.head_dim)).transpose(1, 2) * t_scale
        k_raw = self.k_proj(x)
        if self.k_conv2 is not None:
            k_pad = F.pad(k_raw.transpose(1, 2), (1, 0))
            k_in = k_raw + F.conv1d(k_pad, self.k_conv2.weight.to(x.dtype), groups=self.n_heads * self.head_dim).transpose(1, 2)
        else:
            k_in = k_raw
        k = self.k_norm(k_in.view(B, T, self.n_heads, self.head_dim)).transpose(1, 2)
        v = self.v_proj(x).view(B, T, self.n_heads, self.head_dim).transpose(1, 2)

        kn = self.k_norm(self.k_null.to(x.dtype)).view(1, self.n_heads, 1, self.head_dim).expand(B, -1, 1, -1)
        vn = self.v_null.to(x.dtype).view(1, self.n_heads, 1, self.head_dim).expand(B, -1, 1, -1)
        k_all = torch.cat((kn, k), dim=2)
        v_all = torch.cat((vn, v), dim=2)

        work_dtype = torch.float64 if x.dtype == torch.float64 else torch.float32
        ent_loss = x.new_zeros(())
        probs_out = None
        amp_bf16 = torch.is_autocast_enabled(x.device.type) and torch.get_autocast_dtype(x.device.type) == torch.bfloat16
        if (not compute_entropy) and (not return_attn_probs) and T > 512:
            # P1.7: Chunked Q-tile attention (Q_tile=256) cuts 4K prefill mask peak 16x (~928 -> ~140 MiB, exact parity!)
            with torch.amp.autocast(device_type=x.device.type, enabled=False):
                q_w, k_w, v_w = q.to(work_dtype), k_all.to(work_dtype), v_all.to(work_dtype)
                chunks = []
                for q0 in range(0, T, 256):
                    q1 = min(T, q0 + 256)
                    b_tile = self._build_alibi_additive_mask_tile(q0, q1, x.device, work_dtype)
                    if x.dtype == torch.float64:
                        sc_t = (q_w[:, :, q0:q1] @ k_w[:, :, : q1 + 1].transpose(-1, -2)) + b_tile
                        chunks.append(F.softmax(sc_t, dim=-1) @ v_w[:, :, : q1 + 1])
                    else:
                        chunks.append(
                            F.scaled_dot_product_attention(
                                q_w[:, :, q0:q1], k_w[:, :, : q1 + 1], v_w[:, :, : q1 + 1], attn_mask=b_tile, scale=1.0
                            )
                        )
                    del b_tile
                attn = torch.cat(chunks, dim=2).to(x.dtype)
        else:
            # Q is already temperature-scaled. The extra leading null column
            # makes is_causal=True incorrect (it would also mask the diagonal).
            with torch.amp.autocast(device_type=x.device.type, enabled=False):
                use_fused = self.training and not return_attn_probs
                # The caller's AMP state was captured before entering this block.
                fast = use_fused and amp_bf16 and (x.is_cuda or T <= 256)
                dtype = torch.bfloat16 if fast else work_dtype
                bias = self._train_bias if use_fused else None
                if bias is None or bias.shape[-2] != T or bias.device != x.device or bias.dtype != dtype:
                    bias = self._build_alibi_additive_mask(T, x.device, work_dtype)
                    if fast:
                        # At L<=256, binary slopes and integer distances are exact in BF16.
                        # Align every row for CUTLASS, without adding any attention keys.
                        require(T <= 256, "BF16 additive bias requires training length <= 256")
                        bias = F.pad(bias.to(dtype), (0, (-(T+1)) % 8))[..., :T+1]
                    if use_fused:
                        self._train_bias = bias
                if use_fused:
                    if fast and x.is_cuda:
                        from torch.nn.attention import SDPBackend, sdpa_kernel
                        with sdpa_kernel(SDPBackend.EFFICIENT_ATTENTION):
                            attn = F.scaled_dot_product_attention(
                                q.to(dtype), k_all.to(dtype), v_all.to(dtype),
                                attn_mask=bias.expand(B, -1, -1, -1), scale=1.0)
                        self.last_train_backend = "efficient_bf16_alibi"
                    else:
                        attn = F.scaled_dot_product_attention(
                            q.to(dtype), k_all.to(dtype), v_all.to(dtype), attn_mask=bias, scale=1.0)
                        self.last_train_backend = "sdpa_reference"
                elif x.dtype != torch.float64 and not return_attn_probs:
                    attn = F.scaled_dot_product_attention(
                        q.to(dtype), k_all.to(dtype), v_all.to(dtype), attn_mask=bias, scale=1.0)
                if return_attn_probs or (not use_fused and x.dtype == torch.float64):
                    scores = q.to(work_dtype) @ k_all.to(work_dtype).transpose(-1, -2) + bias
                    p = scores.softmax(dim=-1)
                    attn = p @ v_all.to(work_dtype)
                    if return_attn_probs:
                        probs_out = p
                if compute_entropy:
                    # Late-only exact entropy, excluding H2 from both numerator and denominator.
                    # Slicing before QK avoids computing or backpropagating its scores.
                    def regularized(t):
                        return torch.cat((t[:, :2], t[:, 3:]), dim=1).to(work_dtype)
                    scores = regularized(q) @ regularized(k_all).transpose(-1, -2) + regularized(bias)
                    lp = scores.log_softmax(dim=-1)
                    ent_loss = -(lp.exp() * lp.masked_fill(lp == -torch.inf, 0.)).sum(-1).mean()
                attn = attn.to(x.dtype)

        out = self.o_proj(attn.transpose(1, 2).reshape(B, T, self.n_heads * self.head_dim))
        if return_kv:
            # P1.2: Cache exact full-context post-conv/post-HD tail queries for WD-CSD calibration (0% deviation!)
            self.last_prefill_q_tail = q[0, :, -min(64, T) :, :].detach().clone()
            kv_pack = (k_all, v_all, k_raw[:, -1, :].detach().clone())
        else:
            kv_pack = None
        return out, ent_loss, kv_pack, probs_out


class SwiGLU(nn.Module):
    def __init__(self, d_model: int, hidden: int):
        super().__init__()
        self.gate_up = nn.Linear(d_model, 2 * hidden, bias=False)
        self.down = nn.Linear(hidden, d_model, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        g, u = self.gate_up(x).chunk(2, dim=-1)
        return self.down(F.silu(g) * u)


class FCStaticDeepV3Block(nn.Module):
    def __init__(self, cfg: FCStaticDeepV3Config, has_attn: bool, mlp_hidden: int):
        super().__init__()
        D = cfg.d_model
        require(cfg.norm_style in ("pre_norm", "post_norm"), f"Unsupported norm_style: {cfg.norm_style}")
        self.norm_style = cfg.norm_style
        self.has_attn = has_attn
        self.conv_kernel = cfg.conv_kernel
        self.conv = nn.Conv1d(D, D, kernel_size=cfg.conv_kernel, groups=D, bias=False)
        self.conv_norm = RMSNorm(D)
        self.hd = HouseholderDeltaLayerV3(D, n_heads=cfg.hd_heads, head_dim=cfg.hd_head_dim, backend=cfg.hd_backend)
        self.hd_norm = RMSNorm(D)
        self.attn = (
            MultiHeadHybridAttentionV3(
                D,
                n_heads=cfg.attn_heads,
                head_dim=cfg.attn_head_dim,
                init_log_temp=cfg.init_log_temp,
                alibi_slopes=cfg.alibi_slopes,
                use_k_conv2=cfg.use_k_conv2,
            )
            if has_attn
            else None
        )
        self.attn_norm = RMSNorm(D) if has_attn else None
        self.mlp = SwiGLU(D, mlp_hidden)
        self.mlp_norm = RMSNorm(D)

    def forward(
        self,
        x: torch.Tensor,
        compute_entropy: bool = False,
        return_kv: bool = False,
        return_hd_state: bool = False,
        return_attn_probs: bool = False,
    ):
        B, T, D = x.shape
        ent = x.new_zeros(())
        kv = None
        probs = None
        if self.norm_style == "pre_norm":
            u_c = self.conv_norm(x)
            u_pad = F.pad(u_c.transpose(1, 2), (self.conv_kernel - 1, 0))
            h = x + F.conv1d(u_pad, self.conv.weight.to(x.dtype), groups=D).transpose(1, 2)
            u_h = self.hd_norm(h)
            if return_hd_state:
                hd_out, hd_st = self.hd(u_h, return_state=True)
            else:
                hd_out, hd_st = self.hd(u_h), None
            h = h + hd_out.to(h.dtype)
            if self.attn is not None and self.attn_norm is not None:
                a_out, ent, kv, probs = self.attn(
                    self.attn_norm(h), compute_entropy=compute_entropy, return_kv=return_kv, return_attn_probs=return_attn_probs
                )
                h = h + a_out.to(h.dtype)
            h = h + self.mlp(self.mlp_norm(h)).to(h.dtype)
            return h, ent, kv, hd_st, probs

        x_pad = F.pad(x.transpose(1, 2), (self.conv_kernel - 1, 0))
        h = self.conv_norm(x + F.conv1d(x_pad, self.conv.weight.to(x.dtype), groups=D).transpose(1, 2))
        if return_hd_state:
            hd_out, hd_st = self.hd(h, return_state=True)
        else:
            hd_out, hd_st = self.hd(h), None
        h = self.hd_norm(h + hd_out.to(h.dtype))

        if self.attn is not None and self.attn_norm is not None:
            a_out, ent, kv, probs = self.attn(
                h, compute_entropy=compute_entropy, return_kv=return_kv, return_attn_probs=return_attn_probs
            )
            h = self.attn_norm(h + a_out.to(h.dtype))
        h = self.mlp_norm(h + self.mlp(h).to(h.dtype))
        return h, ent, kv, hd_st, probs


class FCStaticDeepV3(nn.Module):
    """Stage-3 Primary Model: 4L Conv4+HouseholderDelta + 1 Hybrid ALiBi/NoPE + Conv2-K Attn @ L=3."""

    def __init__(self, cfg: FCStaticDeepV3Config):
        super().__init__()
        self.cfg = cfg
        self._ent_reg_coef: float = 0.0
        self.embed = nn.Embedding(cfg.vocab_size, cfg.d_model)
        blocks = []
        for i in range(cfg.n_layers):
            mh = cfg.mlp_hidden_last if (i == cfg.n_layers - 1) else cfg.mlp_hidden
            blocks.append(FCStaticDeepV3Block(cfg, has_attn=(i == cfg.attn_layer), mlp_hidden=mh))
        self.blocks = nn.ModuleList(blocks)
        self.final_norm = RMSNorm(cfg.d_model)
        self.lm_head = nn.Linear(cfg.d_model, cfg.vocab_size, bias=False)
        self._init_weights()

    def _init_weights(self) -> None:
        if self.cfg.norm_style == "pre_norm":
            # Stage-3 v3.1 Fix 1: Preserve raw token identity through Pre-Norm residual highway
            # (verified 98.96% @64 / 97.68% @2x / 93.06% @4x variable-lag copy with 0 extra params!)
            nn.init.normal_(self.embed.weight, std=float(self.cfg.embed_init_std))
            nn.init.normal_(self.lm_head.weight, std=1.0 / math.sqrt(self.cfg.d_model))
            n_sub = 3 * self.cfg.n_layers + 1
            resid_scale = 1.0 / math.sqrt(2.0 * float(n_sub))
            for blk in self.blocks:
                nn.init.normal_(blk.conv.weight, std=0.05)
                nn.init.normal_(blk.hd.in_qkv.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.hd.in_ba.weight, std=0.1 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.hd.out_proj.weight, std=resid_scale / math.sqrt(blk.hd.sd))
                if blk.attn is not None:
                    nn.init.normal_(blk.attn.q_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                    nn.init.normal_(blk.attn.k_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                    nn.init.normal_(blk.attn.v_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                    nn.init.normal_(blk.attn.o_proj.weight, std=1.0 / math.sqrt(self.cfg.attn_heads * self.cfg.attn_head_dim))
                    if blk.attn.k_conv2 is not None:
                        nn.init.uniform_(blk.attn.k_conv2.weight, -0.7, 0.7)
                        # Start H2 as a soft previous-token lookup. All weights remain trainable.
                        with torch.no_grad():
                            sl = slice(2 * self.cfg.attn_head_dim, 3 * self.cfg.attn_head_dim)
                            blk.attn.k_proj.weight[sl].copy_(blk.attn.q_proj.weight[sl])
                            blk.attn.k_conv2.weight[sl, 0, 0].fill_(1.)
                            blk.attn.k_conv2.weight[sl, 0, 1].fill_(-1.)
                            blk.attn.log_temp[2].fill_(-0.45)
                nn.init.normal_(blk.mlp.gate_up.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.mlp.down.weight, std=resid_scale / math.sqrt(blk.mlp.down.in_features))
            return

        nn.init.normal_(self.embed.weight, std=0.02)
        nn.init.normal_(self.lm_head.weight, std=1.0 / math.sqrt(self.cfg.d_model))
        for blk in self.blocks:
            nn.init.normal_(blk.conv.weight, std=0.1)
            nn.init.normal_(blk.hd.in_qkv.weight, std=1.0 / math.sqrt(self.cfg.d_model))
            nn.init.normal_(blk.hd.in_ba.weight, std=0.1 / math.sqrt(self.cfg.d_model))
            nn.init.normal_(blk.hd.out_proj.weight, std=0.5 / math.sqrt(blk.hd.sd))
            if blk.attn is not None:
                nn.init.normal_(blk.attn.q_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.attn.k_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.attn.v_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.attn.o_proj.weight, std=0.5 / math.sqrt(self.cfg.attn_heads * self.cfg.attn_head_dim))
                if blk.attn.k_conv2 is not None:
                    nn.init.normal_(blk.attn.k_conv2.weight, std=0.15)
            nn.init.normal_(blk.mlp.gate_up.weight, std=1.0 / math.sqrt(self.cfg.d_model))
            nn.init.normal_(blk.mlp.down.weight, std=0.5 / math.sqrt(blk.mlp.down.in_features))

    def set_ent_reg_progress(self, progress: float) -> float:
        """Set delayed cosine entropy sharpening coefficient from training progress in [0, 1]."""
        self._ent_reg_coef = delayed_cosine_ent_coef(
            progress, warmup_frac=self.cfg.ent_warmup_frac, max_coef=self.cfg.max_ent_reg_coef
        )
        return self._ent_reg_coef

    def forward(
        self,
        input_ids: torch.Tensor,
        targets: torch.Tensor | None = None,
        return_attn_probs: bool = False,
    ):
        x = self.embed(input_ids)
        comp_ent = (targets is not None) and (self._ent_reg_coef > 0.0)
        ent_sum = x.new_zeros(())
        probs_list: list[torch.Tensor] = []
        for blk in self.blocks:
            x, ent_i, _, _, pr_i = blk(x, compute_entropy=comp_ent, return_attn_probs=return_attn_probs)
            ent_sum = ent_sum + ent_i
            if return_attn_probs and pr_i is not None:
                probs_list.append(pr_i)
        aux = (self._ent_reg_coef * ent_sum) if comp_ent else x.new_zeros(())
        logits = self.lm_head(self.final_norm(x))
        if return_attn_probs:
            return logits, aux, probs_list
        return logits, aux


class FCStaticDeepV3Stream:
    """Exact streaming & certified clustered-archive decoder for FCStaticDeepV3 (zero host syncs!)."""

    def __init__(
        self,
        model: FCStaticDeepV3,
        certified_delta: float = 0.0,
        chronological_blocks: bool = False,
        sparse_backend: str = "ref",
    ):
        self.m = model
        self.cfg = model.cfg
        self.certified_delta = float(certified_delta)
        self.chronological_blocks = bool(chronological_blocks)
        self.sparse_backend = sparse_backend
        self.device = model.embed.weight.device
        self.dtype = model.embed.weight.dtype
        D = self.cfg.d_model

        self.conv_bufs = [torch.zeros(self.cfg.conv_kernel, D, dtype=self.dtype, device=self.device) for _ in range(self.cfg.n_layers)]
        st_dtype = torch.float64 if self.dtype == torch.float64 else torch.float32
        self.hd_states = [
            torch.zeros(1, self.cfg.hd_heads, self.cfg.hd_head_dim, self.cfg.hd_head_dim, dtype=st_dtype, device=self.device)
            for _ in range(self.cfg.n_layers)
        ]
        attn_blk = self.m.blocks[self.cfg.attn_layer]
        require(attn_blk.attn is not None, "Expected global attention on attn_layer")
        self.k_prev_raw = torch.zeros(self.cfg.attn_heads * self.cfg.attn_head_dim, dtype=self.dtype, device=self.device)
        kn = attn_blk.attn.k_norm(attn_blk.attn.k_null.to(self.dtype))
        vn = attn_blk.attn.v_null.to(self.dtype)
        self.archive = ClusteredCertifiedArchiveV3(
            kn, vn, alibi_slopes=attn_blk.attn.alibi_slopes_tuple, n_clusters=self.cfg.n_clusters
        )
        self.t = 0
        self._true_t = torch.tensor(True, dtype=torch.bool, device=self.device)
        self._zero_f64_t = torch.zeros((), dtype=torch.float64, device=self.device)
        self.last_pruned_tokens = 0
        self.last_total_causal_tokens = 0
        self.last_pruned_clusters = 0
        self.last_total_clusters = 0
        self.last_step_cert_ok = True
        self.last_step_cert_ok_t = self._true_t
        self.last_step_cert_queries = 0
        self.last_step_cert_violations = 0
        self.last_step_cert_max_ratio = 0.0
        self.last_step_kept_mask: torch.Tensor | None = None
        self.last_step_pruned_t: torch.Tensor = self._zero_f64_t
        self.last_sparse_backend_used: str = "unqueried"
        self.last_sparse_logit_accum_dtype: str = "unknown"
        self.last_prefill_q_tail: torch.Tensor | None = None

    def clone(self, certified_delta: float | None = None) -> "FCStaticDeepV3Stream":
        dup = FCStaticDeepV3Stream(
            self.m,
            certified_delta=(self.certified_delta if certified_delta is None else certified_delta),
            chronological_blocks=self.chronological_blocks,
            sparse_backend=self.sparse_backend,
        )
        dup.conv_bufs = [b.clone() for b in self.conv_bufs]
        dup.hd_states = [s.clone() for s in self.hd_states]
        dup.k_prev_raw = self.k_prev_raw.clone()
        dup.archive = self.archive.clone()
        dup.last_prefill_q_tail = None if self.last_prefill_q_tail is None else self.last_prefill_q_tail.clone()
        dup.t = self.t
        return dup

    @torch.no_grad()
    def prefill(self, tokens: list[int]) -> torch.Tensor:
        T = len(tokens)
        require(T > 0, "prefill requires non-empty tokens")
        inp = torch.tensor([tokens], dtype=torch.long, device=self.device)
        x = self.m.embed(inp)
        for i, blk in enumerate(self.m.blocks):
            self.conv_bufs[i].zero_()
            n_c = min(self.cfg.conv_kernel, T)
            conv_src = blk.conv_norm(x) if blk.norm_style == "pre_norm" else x
            self.conv_bufs[i][-n_c:] = conv_src[0, T - n_c :]
            need_kv = blk.attn is not None
            x, _, kv_i, hd_st, _ = blk(x, compute_entropy=False, return_kv=need_kv, return_hd_state=True)
            require(hd_st is not None, "Expected HD state during prefill")
            self.hd_states[i] = hd_st
            if need_kv and kv_i is not None:
                k_all, v_all, k_raw_last = kv_i
                self.k_prev_raw.copy_(k_raw_last[0])
                self.last_prefill_q_tail = None if blk.attn is None or blk.attn.last_prefill_q_tail is None else blk.attn.last_prefill_q_tail.clone()
                self.archive.build_prefill_clusters(
                    k_all[0, :, 1:, :], v_all[0, :, 1:, :], chronological=self.chronological_blocks, hybrid_alibi_chronological=True
                )
        self.t = T
        return self.m.lm_head(self.m.final_norm(x[0, -1]))

    def _step_from_embed(self, x_t: torch.Tensor, verify_local_cert: bool = False, sync_telemetry: bool = True) -> torch.Tensor:
        h = x_t
        q_pos = self.t
        for i, blk in enumerate(self.m.blocks):
            cb = self.conv_bufs[i]
            if self.cfg.conv_kernel > 1:
                cb[:-1].copy_(cb[1:].clone())
            if blk.norm_style == "pre_norm":
                u_c = blk.conv_norm(h)
                cb[-1].copy_(u_c)
                w_c = blk.conv.weight[:, 0, :].to(h.dtype)
                c_out = (cb.transpose(0, 1) * w_c).sum(dim=-1)
                h = h + c_out
                hd_out, self.hd_states[i] = blk.hd.step(blk.hd_norm(h), self.hd_states[i])
                h = h + hd_out.to(h.dtype)
            else:
                cb[-1].copy_(h)
                w_c = blk.conv.weight[:, 0, :].to(h.dtype)
                c_out = (cb.transpose(0, 1) * w_c).sum(dim=-1)
                h = blk.conv_norm(h + c_out)
                hd_out, self.hd_states[i] = blk.hd.step(h, self.hd_states[i])
                h = blk.hd_norm(h + hd_out.to(h.dtype))

            if blk.attn is not None and blk.attn_norm is not None:
                att = blk.attn
                a_in = blk.attn_norm(h) if blk.norm_style == "pre_norm" else h
                ts = att.temp_scale(a_in.dtype).view(att.n_heads, 1)
                q_s = att.q_norm(att.q_proj(a_in).view(att.n_heads, att.head_dim)) * ts
                k_raw_t = att.k_proj(a_in)
                if att.k_conv2 is not None:
                    wk = att.k_conv2.weight[:, 0, :].to(a_in.dtype)
                    k_in_t = k_raw_t + wk[:, 0] * self.k_prev_raw + wk[:, 1] * k_raw_t
                else:
                    k_in_t = k_raw_t
                self.k_prev_raw.copy_(k_raw_t)
                k_t = att.k_norm(k_in_t.view(att.n_heads, att.head_dim))
                v_t = att.v_proj(a_in).view(att.n_heads, att.head_dim)
                self.archive.push_step(k_t, v_t, pos=q_pos, sync_vmax=sync_telemetry)
                y_a = self.archive.query(
                    q_s, delta=self.certified_delta, min_keep_clusters=2,
                    query_pos=q_pos, sync_telemetry=sync_telemetry, sparse_backend=self.sparse_backend,
                )
                self.last_step_cert_ok_t = self.archive.last_cert_ok_t
                self.last_step_kept_mask = self.archive.last_kept_cluster_mask
                self.last_step_pruned_t = self.archive.last_pruned_tokens_t
                self.last_sparse_backend_used = self.archive.last_sparse_backend_used
                self.last_sparse_logit_accum_dtype = self.archive.last_sparse_logit_accum_dtype
                if sync_telemetry:
                    self.last_pruned_tokens = self.archive.last_pruned_tokens
                    self.last_total_causal_tokens = self.archive.last_total_causal_tokens
                    self.last_pruned_clusters = self.archive.last_pruned_clusters
                    self.last_total_clusters = self.archive.last_total_clusters
                    self.last_step_cert_ok = self.archive.last_cert_ok
                if verify_local_cert and self.certified_delta > 0.0:
                    ok_v, rat_v = self.archive.verify_query_certificate(q_s, y_a, self.certified_delta, query_pos=q_pos)
                    self.last_step_cert_queries = 1
                    self.last_step_cert_violations = 0 if ok_v else 1
                    self.last_step_cert_max_ratio = rat_v
                    if not ok_v:
                        self.last_step_cert_ok = False
                else:
                    self.last_step_cert_queries = 0
                    self.last_step_cert_violations = 0
                    self.last_step_cert_max_ratio = 0.0
                a_proj = att.o_proj(y_a.reshape(att.n_heads * att.head_dim)).to(h.dtype)
                h = (h + a_proj) if blk.norm_style == "pre_norm" else blk.attn_norm(h + a_proj)
            if blk.norm_style == "pre_norm":
                h = h + blk.mlp(blk.mlp_norm(h)).to(h.dtype)
            else:
                h = blk.mlp_norm(h + blk.mlp(h).to(h.dtype))
        self.t += 1
        return self.m.lm_head(self.m.final_norm(h))

    def step(self, token_id: int, verify_local_cert: bool = False) -> torch.Tensor:
        tok = torch.tensor([token_id], dtype=torch.long, device=self.device)
        return self._step_from_embed(self.m.embed(tok)[0], verify_local_cert=verify_local_cert, sync_telemetry=True)

    def step_tensor(self, tok_1: torch.Tensor, verify_local_cert: bool = False, sync_telemetry: bool = True) -> torch.Tensor:
        return self._step_from_embed(
            self.m.embed(tok_1)[0], verify_local_cert=verify_local_cert, sync_telemetry=(sync_telemetry or verify_local_cert)
        )


class StaticFCStaticDeepV3Decoder:
    """Zero-host-sync static-shape CUDA-Graph decoder for FCStaticDeepV3 (fused BF16-read ALiBi decode!)."""

    def __init__(self, model: FCStaticDeepV3, max_len: int, decode_attn_backend: str = "auto"):
        self.m = model
        self.cfg = model.cfg
        self.max_len = int(max_len)
        self.decode_attn_backend = str(decode_attn_backend)
        self.device = model.embed.weight.device
        self.dtype = model.embed.weight.dtype
        D = self.cfg.d_model
        H, dk = self.cfg.attn_heads, self.cfg.attn_head_dim
        st_dtype = torch.float64 if self.dtype == torch.float64 else torch.float32

        self.conv_bufs = [torch.zeros(self.cfg.conv_kernel, D, dtype=self.dtype, device=self.device) for _ in range(self.cfg.n_layers)]
        self.hd_states = [
            torch.zeros(1, self.cfg.hd_heads, self.cfg.hd_head_dim, self.cfg.hd_head_dim, dtype=st_dtype, device=self.device)
            for _ in range(self.cfg.n_layers)
        ]
        self.k_prev_raw = torch.zeros(H * dk, dtype=self.dtype, device=self.device)
        self.k_buf = torch.zeros(H, self.max_len + 1, dk, dtype=self.dtype, device=self.device)
        self.v_buf = torch.zeros(H, self.max_len + 1, dk, dtype=self.dtype, device=self.device)
        self.tok_buf = torch.zeros(1, dtype=torch.long, device=self.device)
        self.slot_buf = torch.zeros(1, dtype=torch.long, device=self.device)
        self.logits_buf = torch.zeros(self.cfg.vocab_size, dtype=self.dtype, device=self.device)
        # Stage-3 v3.1 Fix 3: Preallocated scratch for fused BF16-read / FP32-accum ALiBi decode
        # (ZERO per-step 10.8 MB FP32 KV re-cast, ZERO dynamic allocs inside CUDA Graph!)
        self._alibi_num_splits = 16
        self._alibi_part_m = torch.zeros(H, self._alibi_num_splits, dtype=torch.float32, device=self.device)
        self._alibi_part_l = torch.zeros(H, self._alibi_num_splits, dtype=torch.float32, device=self.device)
        self._alibi_part_acc = torch.zeros(H, self._alibi_num_splits, dk, dtype=torch.float32, device=self.device)
        self._alibi_out = torch.zeros(H, dk, dtype=self.dtype, device=self.device)
        attn_blk = model.blocks[self.cfg.attn_layer]
        require(attn_blk.attn is not None, "StaticFCStaticDeepV3Decoder requires an attention block")
        # Pre-cache exact contiguous FP32 ALiBi slopes once so .to(bfloat16) never triggers per-step slope casts inside CUDA Graph
        self._alibi_slopes_f32 = torch.tensor(
            attn_blk.attn.alibi_slopes_tuple,
            dtype=torch.float32,
            device=self.device,
        ).contiguous()
        self._fused_alibi_fn = _try_load_sibling_kernel("fused_bf16_alibi_decode.py", ("fused_bf16_alibi_decode",))
        self._fused_alibi_get_be = _try_load_sibling_kernel("fused_bf16_alibi_decode.py", ("get_last_alibi_decode_backend",))
        require(self._fused_alibi_fn is not None, "Missing sibling fused_bf16_alibi_decode.py")
        self.last_decode_attn_backend_used: str = "uninitialized"
        self.t = 0
        self._graph: Any = None

    @torch.no_grad()
    def prefill(self, tokens: list[int]) -> torch.Tensor:
        T = len(tokens)
        require(0 < T < self.max_len, f"Invalid prefill length {T} for max_len={self.max_len}")
        self.k_buf.zero_()
        self.v_buf.zero_()
        inp = torch.tensor([tokens], dtype=torch.long, device=self.device)
        x = self.m.embed(inp)
        for i, blk in enumerate(self.m.blocks):
            self.conv_bufs[i].zero_()
            n_c = min(self.cfg.conv_kernel, T)
            conv_src = blk.conv_norm(x) if blk.norm_style == "pre_norm" else x
            self.conv_bufs[i][-n_c:] = conv_src[0, T - n_c :]
            need_kv = blk.attn is not None
            x, _, kv_i, hd_st, _ = blk(x, compute_entropy=False, return_kv=need_kv, return_hd_state=True)
            require(hd_st is not None, "Expected HD state during static prefill")
            self.hd_states[i].copy_(hd_st)
            if need_kv and kv_i is not None:
                k_all, v_all, k_raw_last = kv_i
                self.k_prev_raw.copy_(k_raw_last[0])
                self.k_buf[:, : T + 1, :].copy_(k_all[0])
                self.v_buf[:, : T + 1, :].copy_(v_all[0])
        self.t = T
        return self.m.lm_head(self.m.final_norm(x[0, -1]))

    def _static_step_body(self) -> None:
        h = self.m.embed(self.tok_buf)[0]
        slot_idx = self.slot_buf  # (1,) holding t + 1 (index 0 = null, index 1+j = token j)
        for i, blk in enumerate(self.m.blocks):
            cb = self.conv_bufs[i]
            if self.cfg.conv_kernel > 1:
                cb[:-1].copy_(cb[1:].clone())
            if blk.norm_style == "pre_norm":
                u_c = blk.conv_norm(h)
                cb[-1].copy_(u_c)
                w_c = blk.conv.weight[:, 0, :].to(h.dtype)
                c_out = (cb.transpose(0, 1) * w_c).sum(dim=-1)
                h = h + c_out
                hd_out, new_st = blk.hd.step(blk.hd_norm(h), self.hd_states[i])
                self.hd_states[i].copy_(new_st)
                h = h + hd_out.to(h.dtype)
            else:
                cb[-1].copy_(h)
                w_c = blk.conv.weight[:, 0, :].to(h.dtype)
                c_out = (cb.transpose(0, 1) * w_c).sum(dim=-1)
                h = blk.conv_norm(h + c_out)
                hd_out, new_st = blk.hd.step(h, self.hd_states[i])
                self.hd_states[i].copy_(new_st)
                h = blk.hd_norm(h + hd_out.to(h.dtype))

            if blk.attn is not None and blk.attn_norm is not None:
                att = blk.attn
                a_in = blk.attn_norm(h) if blk.norm_style == "pre_norm" else h
                ts = att.temp_scale(a_in.dtype).view(att.n_heads, 1)
                q_s = att.q_norm(att.q_proj(a_in).view(att.n_heads, att.head_dim)) * ts
                k_raw_t = att.k_proj(a_in)
                if att.k_conv2 is not None:
                    wk = att.k_conv2.weight[:, 0, :].to(a_in.dtype)
                    k_in_t = k_raw_t + wk[:, 0] * self.k_prev_raw + wk[:, 1] * k_raw_t
                else:
                    k_in_t = k_raw_t
                self.k_prev_raw.copy_(k_raw_t)
                k_t = att.k_norm(k_in_t.view(att.n_heads, att.head_dim))
                v_t = att.v_proj(a_in).view(att.n_heads, att.head_dim)
                self.k_buf.index_copy_(1, slot_idx, k_t.unsqueeze(1))
                self.v_buf.index_copy_(1, slot_idx, v_t.unsqueeze(1))

                # Stage-3 v3.1 Fix 3: Fused BF16-read / FP32-accum ALiBi+NoPE decode (zero FP32 KV copy, zero per-step slope cast!)
                eff_be = "ref" if self.dtype == torch.float64 else self.decode_attn_backend
                eff_slopes = att.alibi_slopes if self.dtype == torch.float64 else self._alibi_slopes_f32
                y_a = self._fused_alibi_fn(
                    q_s,
                    self.k_buf,
                    self.v_buf,
                    eff_slopes,
                    slot_idx,
                    part_m=self._alibi_part_m,
                    part_l=self._alibi_part_l,
                    part_acc=self._alibi_part_acc,
                    out=self._alibi_out,
                    backend=eff_be,
                    num_splits=self._alibi_num_splits,
                )
                if self._fused_alibi_get_be is not None:
                    self.last_decode_attn_backend_used = str(self._fused_alibi_get_be())
                a_proj = att.o_proj(y_a.reshape(att.n_heads * att.head_dim)).to(h.dtype)
                h = (h + a_proj) if blk.norm_style == "pre_norm" else blk.attn_norm(h + a_proj)
            if blk.norm_style == "pre_norm":
                h = h + blk.mlp(blk.mlp_norm(h)).to(h.dtype)
            else:
                h = blk.mlp_norm(h + blk.mlp(h).to(h.dtype))
        self.logits_buf.copy_(self.m.lm_head(self.m.final_norm(h)))

    @torch.no_grad()
    def capture_cuda_graphs(self) -> bool:
        if self.device.type != "cuda":
            return False
        saved_c = [b.clone() for b in self.conv_bufs]
        saved_h = [s.clone() for s in self.hd_states]
        saved_kp = self.k_prev_raw.clone()
        saved_k = self.k_buf.clone()
        saved_v = self.v_buf.clone()
        saved_t = self.t

        self.tok_buf.fill_(0)
        self.slot_buf.fill_(min(self.t + 1, self.max_len))
        s = torch.cuda.Stream()
        s.wait_stream(torch.cuda.current_stream())
        with torch.cuda.stream(s):
            for _ in range(3):
                self._static_step_body()
        torch.cuda.current_stream().wait_stream(s)
        self._graph = torch.cuda.CUDAGraph()
        with torch.cuda.graph(self._graph):
            self._static_step_body()
        torch.cuda.synchronize()

        for b, sb in zip(self.conv_bufs, saved_c):
            b.copy_(sb)
        for s, sh in zip(self.hd_states, saved_h):
            s.copy_(sh)
        self.k_prev_raw.copy_(saved_kp)
        self.k_buf.copy_(saved_k)
        self.v_buf.copy_(saved_v)
        self.t = saved_t
        return True

    def release_graphs(self) -> None:
        self._graph = None

    @torch.no_grad()
    def step_tensor(self, tok_1: torch.Tensor, slot_1: torch.Tensor) -> torch.Tensor:
        require(self.t < self.max_len, f"StaticFCStaticDeepV3Decoder overflow: t={self.t} >= {self.max_len}")
        self.tok_buf.copy_(tok_1)
        self.slot_buf.copy_(slot_1)
        if self._graph is not None:
            self._graph.replay()
        else:
            self._static_step_body()
        self.t += 1
        return self.logits_buf


# ---------------------------------------------------------------------------
# 4. Matched Baselines (Self-Contained inside harness/baselines_v3.py!)
# ---------------------------------------------------------------------------


def _load_stage2_baselines():
    if __package__:
        from . import baselines_v3 as _b3
        return _b3
    _hdir = str(pathlib.Path(__file__).resolve().parent)
    if _hdir not in sys.path:
        sys.path.insert(0, _hdir)
    import baselines_v3 as _b3
    return _b3


# ---------------------------------------------------------------------------
# 5. Stage-3 Registry, Parameter Parity, & Dual Algorithmic/Executed MACs
# ---------------------------------------------------------------------------


def build_arm_v3(arm: str, hd_backend: str = "ref") -> nn.Module:
    """Build any Stage-3 arm with <=0.031% parameter parity around 962,944 params."""
    if arm in ("llama", "qwen4_mini"):
        b3 = _load_stage2_baselines()
        return b3.build_baseline_arm(arm)
    if arm == "fc_v3_nope_warm":
        return FCStaticDeepV3(
            FCStaticDeepV3Config(
                hd_backend=hd_backend,
                alibi_slopes=(0.0, 0.0, 0.0, 0.0),
                use_k_conv2=False,
                mlp_hidden=368,
                mlp_hidden_last=358,
            )
        )
    if arm == "fc_v3_alibi_only":
        return FCStaticDeepV3(
            FCStaticDeepV3Config(
                hd_backend=hd_backend,
                alibi_slopes=(0.0625, 0.015625, 0.0, 0.0),
                use_k_conv2=False,
                mlp_hidden=368,
                mlp_hidden_last=358,
            )
        )
    if arm == "fc_v3_conv2k_only":
        return FCStaticDeepV3(
            FCStaticDeepV3Config(
                hd_backend=hd_backend,
                alibi_slopes=(0.0, 0.0, 0.0, 0.0),
                use_k_conv2=True,
                mlp_hidden=368,
                mlp_hidden_last=357,
            )
        )
    if arm == "fc_static_deep_v3_2":
        return FCStaticDeepV3(
            FCStaticDeepV3Config(
                hd_backend=hd_backend,
                alibi_slopes=(0.0625, 0.015625, 0.0, 0.0),
                use_k_conv2=True,
                mlp_hidden=368,
                mlp_hidden_last=357,
            )
        )
    raise ValueError(f"Unknown Stage-3 arm: {arm}")


def count_params(model: nn.Module) -> int:
    return sum(p.numel() for p in model.parameters() if p.requires_grad)


def expected_profiled_mm_flops_per_seq_v3(arm: str, t: int = 256) -> int:
    """Exact dimension-derived fwd+bwd aten.mm FLOPs/seq for step-0 FlopCounterMode cross-checks (R8 P0.2/P1.1)."""
    if arm == "llama":
        return 6 * t * (5 * (4 * 128 * 128 + 3 * 128 * 296) + 128 * 256)
    if arm == "qwen4_mini":
        # Non-conv linear projections + QSA + MoE + HC + lm_head (excludes 3*256*4 = 3,072 conv1d MACs/tok)
        mm_tok = (
            3 * (128 * 528)
            + 128 * 592
            + 9 * 2 * 512 * 16 + 8 * 512 * 4
            + 4 * 128 * (8 + 1 + 3 * 3 * 32)
            + 128 * 256
        )
        return 6 * t * mm_tok
    if arm in ("fc_v3_nope_warm", "fc_v3_alibi_only", "fc_v3_conv2k_only", "fc_static_deep_v3_2"):
        use_k_conv2 = arm in ("fc_v3_conv2k_only", "fc_static_deep_v3_2")
        D, V, n_layers = 128, 256, 4
        hd_h, hd_d, att_h, att_d = 4, 32, 4, 32
        sd = hd_h * hd_d
        hd_mm_tok = D * (3 * sd + 2 * hd_h) + sd * D
        attn_mm_tok = 4 * D * (att_h * att_d)
        mlp_last = 357 if use_k_conv2 else 358
        mlp_tok = (3 * 3 * D * 368) + (3 * D * mlp_last)
        return 6 * t * (n_layers * hd_mm_tok + attn_mm_tok + mlp_tok + D * V)
    raise ValueError(f"Unknown Stage-3 arm: {arm}")


def expected_llama_profiled_sdpa_flops_per_seq(t: int = 256) -> tuple[int, int]:
    """Exact dimension-derived FlopCounterMode (sdpa_fwd, sdpa_bwd) FLOPs/seq for 5L Llama FlashAttention."""
    sdpa_fwd = 2 * 5 * 2 * 128 * t * t
    sdpa_bwd = 5 * 5 * 2 * 128 * t * t
    return sdpa_fwd, sdpa_bwd


def charged_train_flops_per_seq_v3(
    arm: str,
    t: int = 256,
    executed: bool = False,
    llama_sdpa_backend: str = "flash",
) -> int:
    """Exact train FLOPs/seq (fwd+bwd): backend-exact Llama SDPA, Qwen GDN bwd asymmetry, & fused HD GEMM FLOPs."""
    if arm in ("llama", "qwen4_mini"):
        b3 = _load_stage2_baselines()
        return int(b3.charged_train_flops_per_seq_baseline(arm, t, executed=executed, llama_sdpa_backend=llama_sdpa_backend))
    if not executed:
        return 6 * charged_train_macs_per_seq_v3(arm, t, executed=False)
    if arm in ("fc_v3_nope_warm", "fc_v3_alibi_only", "fc_v3_conv2k_only", "fc_static_deep_v3_2"):
        use_k_conv2 = arm in ("fc_v3_conv2k_only", "fc_static_deep_v3_2")
        D, V, n_layers, conv_k = 128, 256, 4, 4
        hd_h, hd_d, att_h, att_d = 4, 32, 4, 32
        cs = 32
        nc = (t + cs - 1) // cs if t > 0 else 0
        sd = hd_h * hd_d
        hd_proj_tok = conv_k * D + D * (3 * sd + 2 * hd_h) + sd * D
        attn_proj_tok = 4 * D * (att_h * att_d) + (2 * att_h * att_d if use_k_conv2 else 0)
        attn_seq_exec = (t * (t + 1)) * att_h * (2 * att_d)
        mlp_last = 357 if use_k_conv2 else 358
        mlp_tok = (3 * 3 * D * 368) + (3 * D * mlp_last)
        non_hd_exec_macs = t * (n_layers * hd_proj_tok + attn_proj_tok + mlp_tok + D * V)
        # Exact fused HD GEMM FLOPs (fwd + recomputation + reverse from roofline.py/KERNEL_DESIGN_AND_PROOFS.md):
        # 2 * chunks_per_seq * (16*C^3 + 16*C^2*D + 11*C*D^2)
        chunks_seq = n_layers * hd_h * nc
        hd_gemm_macs_chunk = 16 * (cs ** 3) + 16 * (cs ** 2) * hd_d + 11 * cs * (hd_d ** 2)
        fused_hd_flops_seq = 2 * chunks_seq * hd_gemm_macs_chunk
        # Masked SDPA executes the full rectangle including null. Backward recomputes QK.
        return 6 * non_hd_exec_macs + 7 * attn_seq_exec + fused_hd_flops_seq
    raise ValueError(f"Unknown Stage-3 arm: {arm}")


def charged_train_macs_per_seq_v3(
    arm: str,
    t: int = 256,
    executed: bool = False,
    llama_sdpa_backend: str = "flash",
) -> int:
    """Exact dual algorithmic (executed=False) & fused-GEMM executed (executed=True) MACs/seq."""
    if arm in ("llama", "qwen4_mini"):
        b3 = _load_stage2_baselines()
        return int(b3.charged_train_macs_per_seq_baseline(arm, t, executed=executed, llama_sdpa_backend=llama_sdpa_backend))
    if arm in ("fc_v3_nope_warm", "fc_v3_alibi_only", "fc_v3_conv2k_only", "fc_static_deep_v3_2"):
        if executed:
            return (charged_train_flops_per_seq_v3(arm, t, executed=True) + 3) // 6
        use_k_conv2 = arm in ("fc_v3_conv2k_only", "fc_static_deep_v3_2")
        D, V, n_layers, conv_k = 128, 256, 4, 4
        hd_h, hd_d, att_h, att_d = 4, 32, 4, 32
        sd = hd_h * hd_d
        hd_proj_tok = conv_k * D + D * (3 * sd + 2 * hd_h) + sd * D
        hd_state_tok = hd_h * 3 * (hd_d ** 2)
        attn_proj_tok = 4 * D * (att_h * att_d) + (2 * att_h * att_d if use_k_conv2 else 0)
        attn_pairs = t * (t + 3) // 2
        attn_seq = attn_pairs * att_h * (2 * att_d)
        mlp_last = 357 if use_k_conv2 else 358
        mlp_tok = (3 * 3 * D * 368) + (3 * D * mlp_last)
        return (
            t * (n_layers * (hd_proj_tok + hd_state_tok) + attn_proj_tok + mlp_tok + D * V)
            + attn_seq
        )
    raise ValueError(f"Unknown Stage-3 arm: {arm}")


def verify_fp64_causal_leak(arm: str, model: nn.Module, seq_len: int = 32, seed: int = 370) -> float:
    """Deterministic FP64 CPU causal-leak oracle (fail-closed on NaN/Inf!)."""
    orig_device = next(model.parameters()).device
    orig_dtype = next(model.parameters()).dtype
    was_train = model.training
    m64 = build_arm_v3(arm, hd_backend="ref").double().eval()
    m64.load_state_dict({k: v.detach().cpu().double() for k, v in model.state_dict().items()})
    gen = torch.Generator(device="cpu").manual_seed(seed)
    x = torch.randint(0, 256, (2, seq_len), dtype=torch.long, generator=gen)
    max_leak = 0.0
    with torch.no_grad():
        base_logits, _ = m64(x)
        if not bool(torch.isfinite(base_logits).all().item()):
            del m64
            return float("inf")
        for cut in (1, 3, 4, 7, 13, 19, 27):
            if cut >= seq_len:
                continue
            alt = x.clone()
            alt[:, cut:] = (alt[:, cut:] + 17) % 256
            alt_logits, _ = m64(alt)
            if not bool(torch.isfinite(alt_logits).all().item()):
                del m64
                return float("inf")
            diff = float((base_logits[:, :cut] - alt_logits[:, :cut]).abs().max().item())
            if not math.isfinite(diff):
                del m64
                return float("inf")
            if diff > max_leak:
                max_leak = diff
    del m64
    require(next(model.parameters()).device == orig_device and next(model.parameters()).dtype == orig_dtype and model.training == was_train, "Model mutated during FP64 probe")
    return max_leak


def verify_bf16_causal_leak(
    arm: str,
    model: nn.Module,
    seq_len: int = 520,
    cuts: tuple[int, ...] = (1, 256, 257, 512, 513, 514),
    seed: int = 370,
) -> float:
    """BF16 long-sequence causal-leak oracle probing mantissa boundaries (256/257, 512/513/514) & NaN fail-closed."""
    orig_device = next(model.parameters()).device
    orig_dtype = next(model.parameters()).dtype
    was_train = model.training
    m_bf = build_arm_v3(arm, hd_backend="ref").to(device="cpu", dtype=torch.bfloat16).eval()
    m_bf.load_state_dict({k: v.detach().cpu().to(torch.bfloat16) for k, v in model.state_dict().items()})
    gen = torch.Generator(device="cpu").manual_seed(seed + 11)
    x = torch.randint(0, 256, (1, seq_len), dtype=torch.long, generator=gen)
    max_leak = 0.0
    with torch.no_grad():
        base_logits, _ = m_bf(x)
        if not bool(torch.isfinite(base_logits).all().item()):
            del m_bf
            return float("inf")
        for cut in cuts:
            if cut >= seq_len:
                continue
            alt = x.clone()
            alt[:, cut:] = (alt[:, cut:] + 19) % 256
            alt_logits, _ = m_bf(alt)
            if not bool(torch.isfinite(alt_logits).all().item()):
                del m_bf
                return float("inf")
            diff = float((base_logits[:, :cut].float() - alt_logits[:, :cut].float()).abs().max().item())
            if not math.isfinite(diff):
                del m_bf
                return float("inf")
            if diff > max_leak:
                max_leak = diff
    del m_bf
    require(next(model.parameters()).device == orig_device and next(model.parameters()).dtype == orig_dtype and model.training == was_train, "Model mutated during BF16 probe")
    return max_leak
