#!/usr/bin/env python3
"""Stage-2 Frontier Post-Transformer Architectures: FC-Net v2 (Post-Blinded-R1 Hardened).

Closes ALL R1 blinded-audit blockers in architecture layer:
  - B1: Scaled, overflow/underflow-free FP64 outward-enclosed L2 norms (v_max, q_norm, ball_rho)
        and scaled Higham dot enclosures; fail-closed dense fallback on any non-finite/overflow bound.
  - B2: Rigorous downward-enclosed retained dot lower bounds (defeating BF16 2^65 cancellation)
        and upward-rounded dropped mass bounds before any pruning decision.
  - B3: Full per-query certificate verification (upper bounds, lower bounds, local error bound)
        with explicit single-cast vs dual-cast rounding allowance.
  - B4: Full causal token denominator (Hq * total_tokens incl. live tail & remainder, excl. null)
        + active cfg.prune_auto_gate wiring.
  - B6: Strictly causal per-position Qwen4MiniMoE load-balancing aux (0.0 future gradient leak).
  - B7: Complete archive reset (tensors, counts, bounds, telemetry, v_max) on every rebuild.
  - B9: Exact executed MAC ledger including BOTH unit-lower-triangular solves & padded chunks.
  - B12: Zero-host-sync step_tensor() across LlamaStream, Qwen4MiniStream, FCNetV2Stream, and
         Static*Decoders for 100% identical decode timing protocols.
  - N2: Direct per-token causal entropy row exposure (return_ent_rows=True).

All 5 arms match Llama's 962,944 parameters within <=0.031% (strict H4=0, 0 bare asserts).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import torch
import torch.nn as nn
from torch.nn import functional as F

EPS64 = float(torch.finfo(torch.float64).eps)
TINY64 = float(torch.finfo(torch.float64).tiny)


class _NoTF32:
    """Temporarily force strict IEEE FP32 matmuls (N1 audit safeguard)."""

    def __enter__(self) -> None:
        self._prev_matmul = torch.backends.cuda.matmul.allow_tf32
        self._prev_cudnn = torch.backends.cudnn.allow_tf32
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False

    def __exit__(self, exc_type, exc, tb) -> None:
        torch.backends.cuda.matmul.allow_tf32 = self._prev_matmul
        torch.backends.cudnn.allow_tf32 = self._prev_cudnn


def require(condition: bool, detail: object) -> None:
    """R4-safe invariant check that remains active under python -O."""
    if not condition:
        raise RuntimeError(str(detail))


def safe_l2_norm_upper(x: torch.Tensor, dim: int = -1, keepdim: bool = False) -> torch.Tensor:
    """B1 Fix: Overflow-free, underflow-free outward-enclosed FP64 L2 norm upper bound.

    Scales by s = max_i |x_i| before squaring so neither (1e-200)^2 underflow nor (1e200)^2
    overflow can corrupt the norm. Returns NaN on non-finite input.
    """
    x64 = x.to(torch.float64)
    d = int(x64.shape[dim])
    if d == 0:
        out = x64.new_zeros(x64.shape[:dim] + ((1,) if keepdim else ()) + x64.shape[dim + 1 :])
        return out
    gamma_d = (d * EPS64) / (1.0 - d * EPS64)
    all_fin = torch.isfinite(x64).all(dim=dim, keepdim=True)
    x_clean = torch.where(all_fin, x64, torch.zeros_like(x64))
    s = x_clean.abs().amax(dim=dim, keepdim=True)
    nonzero = s > 0.0
    s_safe = torch.where(nonzero, s, torch.ones_like(s))
    u = x_clean / s_safe  # max |u_i| == 1 on nonzero rows -> zero underflow/overflow!
    ru = torch.sqrt((u * u).sum(dim=dim, keepdim=True))
    ru_up = ru * (1.0 + 4.0 * gamma_d) + 4.0 * EPS64 * math.sqrt(float(d))
    prod = s * ru_up
    inf_t = torch.full_like(prod, float("inf"))
    up = torch.nextafter(torch.nextafter(prod, inf_t), inf_t)
    up = torch.where(nonzero, up, torch.zeros_like(up))
    up = torch.where(all_fin & torch.isfinite(up), up, torch.full_like(up, float("nan")))
    return up if keepdim else up.squeeze(dim)


def safe_dot_bounds(a: torch.Tensor, b: torch.Tensor, dim: int = -1) -> tuple[torch.Tensor, torch.Tensor]:
    """B1 + B2 Fix: Rigorous FP64 interval enclosure [lb, ub] on exact real dot product sum_i a_i b_i.

    Scales a by s_a = max|a_i| and b by s_b = max|b_i| so scaled products lie in [-1, 1] with
    ZERO overflow and explicit Higham + subnormal error allowance in both scaled & unscaled spaces.
    Handles extreme mixed exponents (e.g., 1e-200 * 1e200 = 1.0) and catastrophic cancellation
    (e.g., 2^65 - 1024 - 2^65 + 1024) soundly. Returns (NaN, NaN) if inputs or scale product
    are non-finite (enabling fail-closed fallback).
    """
    a64, b64 = torch.broadcast_tensors(a.to(torch.float64), b.to(torch.float64))
    d = int(a64.shape[dim])
    if d == 0:
        z = a64.sum(dim=dim)
        return z, z
    gamma_d = (d * EPS64) / (1.0 - d * EPS64)

    fin_a = torch.isfinite(a64).all(dim=dim, keepdim=True)
    fin_b = torch.isfinite(b64).all(dim=dim, keepdim=True)
    fin_in = fin_a & fin_b
    ac = torch.where(fin_in, a64, torch.zeros_like(a64))
    bc = torch.where(fin_in, b64, torch.zeros_like(b64))

    sa = ac.abs().amax(dim=dim, keepdim=True)
    sb = bc.abs().amax(dim=dim, keepdim=True)
    both_nz = (sa > 0.0) & (sb > 0.0)
    sa_safe = torch.where(sa > 0.0, sa, torch.ones_like(sa))
    sb_safe = torch.where(sb > 0.0, sb, torch.ones_like(sb))

    # Scale in log2-safe split if sa*sb might overflow/underflow directly
    ah = ac / sa_safe
    bh = bc / sb_safe
    p_hat = (ah * bh).sum(dim=dim, keepdim=True)
    m_hat = (ah.abs() * bh.abs()).sum(dim=dim, keepdim=True)
    e_hat = 4.0 * gamma_d * m_hat + 4.0 * float(d) * TINY64

    # Scale product s_prod = sa * sb; check exact finiteness!
    s_prod = sa * sb
    ok = fin_in & torch.isfinite(s_prod)
    # Note: if sa > 0 and sb > 0 but s_prod underflowed to 0.0, residual exact magnitude is <= d * TINY64!
    underflow_pad = torch.where(both_nz & (s_prod == 0.0), torch.full_like(s_prod, float(d) * TINY64), torch.zeros_like(s_prod))
    base_pad = 4.0 * float(d) * TINY64

    ub_raw = s_prod * (p_hat + e_hat) + underflow_pad + torch.where(both_nz, torch.full_like(s_prod, base_pad), torch.zeros_like(s_prod))
    lb_raw = s_prod * (p_hat - e_hat) - underflow_pad - torch.where(both_nz, torch.full_like(s_prod, base_pad), torch.zeros_like(s_prod))

    pos_inf = torch.full_like(ub_raw, float("inf"))
    neg_inf = torch.full_like(lb_raw, float("-inf"))
    ub = torch.nextafter(torch.nextafter(ub_raw, pos_inf), pos_inf)
    lb = torch.nextafter(torch.nextafter(lb_raw, neg_inf), neg_inf)

    ub = torch.where(both_nz, ub, torch.zeros_like(ub))
    lb = torch.where(both_nz, lb, torch.zeros_like(lb))
    all_ok = ok & torch.isfinite(ub) & torch.isfinite(lb)
    nan_t = torch.full_like(ub, float("nan"))
    ub = torch.where(all_ok, ub, nan_t).squeeze(dim)
    lb = torch.where(all_ok, lb, nan_t).squeeze(dim)
    return lb, ub


def _indep_dot_bounds_fp64(a64: torch.Tensor, b64: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """R2-4 Standalone Independent Verifier Helper: scaled FP64 dot interval [lb, ub] along dim=-1.

    Completely decoupled from ClusteredCertifiedArchive & safe_dot_bounds so producer faults
    cannot propagate into independent certificate verification.
    """
    a_b, b_b = torch.broadcast_tensors(a64.to(torch.float64), b64.to(torch.float64))
    d = int(a_b.shape[-1])
    if d == 0:
        z = a_b.sum(dim=-1)
        return z, z
    gamma_d = (d * EPS64) / (1.0 - d * EPS64)
    fin = torch.isfinite(a_b).all(dim=-1, keepdim=True) & torch.isfinite(b_b).all(dim=-1, keepdim=True)
    ac = torch.where(fin, a_b, torch.zeros_like(a_b))
    bc = torch.where(fin, b_b, torch.zeros_like(b_b))
    sa = ac.abs().amax(dim=-1, keepdim=True)
    sb = bc.abs().amax(dim=-1, keepdim=True)
    nz = (sa > 0.0) & (sb > 0.0)
    ah = ac / torch.where(sa > 0.0, sa, torch.ones_like(sa))
    bh = bc / torch.where(sb > 0.0, sb, torch.ones_like(sb))
    p_hat = (ah * bh).sum(dim=-1, keepdim=True)
    m_hat = (ah.abs() * bh.abs()).sum(dim=-1, keepdim=True)
    e_hat = 4.0 * gamma_d * m_hat + 4.0 * float(d) * TINY64
    sp = sa * sb
    ok = fin & torch.isfinite(sp)
    uf = torch.where(nz & (sp == 0.0), torch.full_like(sp, float(d) * TINY64), torch.zeros_like(sp))
    bp = torch.where(nz, torch.full_like(sp, 4.0 * float(d) * TINY64), torch.zeros_like(sp))
    pos_inf = torch.full_like(sp, float("inf"))
    neg_inf = torch.full_like(sp, float("-inf"))
    ub = torch.nextafter(torch.nextafter(sp * (p_hat + e_hat) + uf + bp, pos_inf), pos_inf)
    lb = torch.nextafter(torch.nextafter(sp * (p_hat - e_hat) - uf - bp, neg_inf), neg_inf)
    ub = torch.where(nz, ub, torch.zeros_like(ub))
    lb = torch.where(nz, lb, torch.zeros_like(lb))
    good = ok & torch.isfinite(ub) & torch.isfinite(lb)
    nan_t = torch.full_like(ub, float("nan"))
    return torch.where(good, lb, nan_t).squeeze(-1), torch.where(good, ub, nan_t).squeeze(-1)


def _indep_lse_lower_fp64(dot_lb: torch.Tensor, valid_mask: torch.Tensor) -> torch.Tensor:
    """R2-4 Standalone Independent Verifier Helper: downward-enclosed logsumexp lower bound."""
    has_any = valid_mask.any(dim=-1, keepdim=True)
    fin_valid = torch.where(valid_mask, torch.isfinite(dot_lb), torch.ones_like(valid_mask)).all(dim=-1, keepdim=True)
    ok = has_any & fin_valid
    masked = torch.where(valid_mask & ok, dot_lb, torch.full_like(dot_lb, float("-inf")))
    l_max = masked.amax(dim=-1, keepdim=True)
    n_val = valid_mask.to(torch.float64).sum(dim=-1, keepdim=True).clamp_min(1.0)
    diff = torch.where(valid_mask & ok, (masked - l_max).clamp_min(-745.0), torch.full_like(dot_lb, -1000.0))
    terms = torch.where(valid_mask & ok, torch.exp(diff), torch.zeros_like(dot_lb))
    s_lb = (terms.sum(dim=-1, keepdim=True) * (1.0 - (4.0 * n_val + 8.0) * EPS64)).clamp_min(1.0)
    log_s_lb = (torch.log(s_lb) * (1.0 - 4.0 * EPS64) - 4.0 * EPS64).clamp_min(0.0)
    m_raw = l_max + log_s_lb - 4.0 * EPS64 * l_max.abs()
    neg_inf = torch.full_like(m_raw, float("-inf"))
    m_lb = torch.nextafter(torch.nextafter(m_raw, neg_inf), neg_inf)
    return torch.where(ok & torch.isfinite(m_lb), m_lb, torch.full_like(m_lb, float("nan")))


def _indep_log_drop_upper_fp64(
    ub: torch.Tensor,
    cnt_indep: torch.Tensor,
    drop_mask: torch.Tensor,
    m_lb: torch.Tensor,
) -> torch.Tensor:
    """R2-4 Standalone Independent Verifier Helper: upward log-domain dropped-mass bound."""
    Hq, C = ub.shape
    pos_inf = torch.full_like(ub, float("inf"))
    neg_inf = torch.full_like(ub, float("-inf"))
    lc = torch.log(cnt_indep.clamp_min(1.0))
    lc_up = torch.nextafter(lc * (1.0 + 4.0 * EPS64) + 4.0 * EPS64, pos_inf)
    raw_l = lc_up + (ub - m_lb)
    pad_l = 8.0 * EPS64 * (lc_up.abs() + ub.abs() + m_lb.abs() + 1.0)
    l_up = torch.where(drop_mask, torch.nextafter(torch.nextafter(raw_l + pad_l, pos_inf), pos_inf), neg_inf)
    has_any = drop_mask.any(dim=-1)
    any_nan = torch.where(drop_mask, torch.isnan(l_up), torch.zeros_like(drop_mask)).any(dim=-1)
    any_pinf = torch.where(drop_mask, l_up == float("inf"), torch.zeros_like(drop_mask)).any(dim=-1)
    l_max = l_up.amax(dim=-1, keepdim=True)
    shift = torch.where(drop_mask & (~any_nan.unsqueeze(-1)) & (~any_pinf.unsqueeze(-1)), l_up - l_max, torch.full_like(l_up, -1000.0))
    exp_up = torch.where(drop_mask, torch.exp(shift.clamp_min(-745.0)) * (1.0 + 8.0 * EPS64) + TINY64, torch.zeros_like(l_up))
    s_up = exp_up.sum(dim=-1) * (1.0 + 4.0 * float(C) * EPS64)
    log_s_up = torch.log(s_up.clamp_min(1.0)) * (1.0 + 4.0 * EPS64) + 4.0 * EPS64
    lm_sq = l_max.squeeze(-1)
    p1 = torch.full((Hq,), float("inf"), dtype=torch.float64, device=ub.device)
    n1 = torch.full((Hq,), float("-inf"), dtype=torch.float64, device=ub.device)
    res = torch.nextafter(torch.nextafter(lm_sq + log_s_up + 4.0 * EPS64 * (lm_sq.abs() + 1.0), p1), p1)
    res = torch.where(has_any, res, n1)
    res = torch.where(any_pinf, p1, res)
    return torch.where(any_nan, torch.full_like(res, float("nan")), res)


def _indep_log_delta_lower_fp64(delta: float) -> float:
    ld = math.log(delta)
    return math.nextafter(math.nextafter(ld - 8.0 * EPS64 * (abs(ld) + 1.0), -math.inf), -math.inf)


def _indep_l2_norm_upper_fp64(x64: torch.Tensor) -> torch.Tensor:
    """R2-4 Standalone Independent Verifier Helper: overflow/underflow-free FP64 L2 norm upper bound on dim=-1."""
    x_f = x64.to(torch.float64)
    d = int(x_f.shape[-1])
    if d == 0:
        return x_f.sum(dim=-1)
    gamma_d = (d * EPS64) / (1.0 - d * EPS64)
    fin = torch.isfinite(x_f).all(dim=-1, keepdim=True)
    xc = torch.where(fin, x_f, torch.zeros_like(x_f))
    s = xc.abs().amax(dim=-1, keepdim=True)
    nz = s > 0.0
    u = xc / torch.where(nz, s, torch.ones_like(s))
    ru = torch.sqrt((u * u).sum(dim=-1, keepdim=True))
    ru_up = ru * (1.0 + 4.0 * gamma_d) + 4.0 * EPS64 * math.sqrt(float(d))
    prod = s * ru_up
    pos_inf = torch.full_like(prod, float("inf"))
    up = torch.nextafter(torch.nextafter(prod, pos_inf), pos_inf)
    up = torch.where(nz, up, torch.zeros_like(up))
    return torch.where(fin & torch.isfinite(up), up, torch.full_like(up, float("nan"))).squeeze(-1)


def _indep_dense_attn_fp64(
    q64: torch.Tensor,
    base_k64: torch.Tensor,
    base_v64: torch.Tensor,
    kc: torch.Tensor | None,
    vc: torch.Tensor | None,
    mk: torch.Tensor | None,
) -> torch.Tensor:
    """R2-4 Standalone Independent Verifier Helper: exact FP64 dense reference output."""
    Hq = int(q64.shape[0])
    if kc is None or vc is None or mk is None:
        sc = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1)
        probs = F.softmax(sc, dim=-1)
        return (probs.unsqueeze(1) @ base_v64).squeeze(1)
    C, M, dk = int(kc.shape[1]), int(kc.shape[2]), int(kc.shape[3])
    dv = int(vc.shape[3])
    flat_k = kc.reshape(Hq, C * M, dk)
    flat_v = vc.reshape(Hq, C * M, dv)
    flat_m = mk.reshape(Hq, C * M)
    sc_b = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1)
    sc_c = (q64.unsqueeze(1) @ flat_k.transpose(-1, -2)).squeeze(1).masked_fill(~flat_m, float("-inf"))
    probs = F.softmax(torch.cat((sc_b, sc_c), dim=-1), dim=-1)
    nb = int(base_k64.shape[1])
    return (probs[:, :nb].unsqueeze(1) @ base_v64).squeeze(1) + (probs[:, nb:].unsqueeze(1) @ flat_v).squeeze(1)


def _indep_cert_error_bound_fp64(
    v_max_f: float,
    total_tokens: int,
    dk: int,
    dv: int,
    delta: float,
    out_dtype: torch.dtype,
) -> float:
    """R2-4 Standalone Independent Verifier Helper: length-N outward-rounded FP64/cast error bound."""
    if not (math.isfinite(delta) and 0.0 <= delta <= 1.0 and math.isfinite(v_max_f) and v_max_f >= 0.0):
        return float("nan")
    n_tok = max(1, int(total_tokens) + 1)
    if float(n_tok) * EPS64 >= 0.01:
        return float("nan")
    gamma_n = (float(n_tok) * EPS64) / (1.0 - float(n_tok) * EPS64)
    f_out = torch.finfo(out_dtype)
    sqrt_dv_up = math.nextafter(math.sqrt(float(dv)), math.inf)
    acc_slack = (32.0 * float(dk + dv) * EPS64 + 16.0 * gamma_n * sqrt_dv_up) * v_max_f + sqrt_dv_up * TINY64
    cast_slack = (
        (0.5 * float(f_out.eps) * sqrt_dv_up * v_max_f + sqrt_dv_up * float(f_out.tiny))
        if out_dtype != torch.float64
        else 0.0
    )
    raw = 2.0 * v_max_f * delta + acc_slack + cast_slack
    return math.nextafter(math.nextafter(raw * (1.0 + 16.0 * EPS64), math.inf), math.inf)


class RMSNorm(nn.Module):
    """Standard RMSNorm (optionally zero-centered 1+w to mirror Qwen4MoeTextRMSNorm)."""

    def __init__(self, dim: int, group_size: int | None = None, eps: float = 1e-6, zero_centered: bool = False):
        super().__init__()
        self.dim = dim
        self.group_size = group_size
        self.eps = eps
        self.zero_centered = zero_centered
        self.weight = nn.Parameter(torch.zeros(dim) if zero_centered else torch.ones(dim))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        orig_dtype = x.dtype
        work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
        xf = x.to(work_dtype)
        if self.group_size is not None:
            xf = xf.reshape(*xf.shape[:-1], -1, self.group_size)
        normed = xf * torch.rsqrt(xf.pow(2).mean(-1, keepdim=True) + self.eps)
        if self.group_size is not None:
            normed = normed.flatten(-2)
        w = self.weight.to(work_dtype)
        scale = (1.0 + w) if self.zero_centered else w
        return (normed * scale).to(orig_dtype)


class RMSNormGated(nn.Module):
    """Norm-before-gate matching Qwen4MoeTextRMSNormGated."""

    def __init__(self, dim: int, eps: float = 1e-6, activation: str = "sigmoid"):
        super().__init__()
        self.weight = nn.Parameter(torch.ones(dim))
        self.eps = eps
        self.activation = activation

    def forward(self, x: torch.Tensor, gate: torch.Tensor) -> torch.Tensor:
        orig_dtype = x.dtype
        work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
        xf = x.to(work_dtype)
        gf = gate.to(work_dtype)
        normed = xf * torch.rsqrt(xf.pow(2).mean(-1, keepdim=True) + self.eps)
        act = torch.sigmoid(gf) if self.activation == "sigmoid" else F.silu(gf)
        return (normed * self.weight.to(work_dtype) * act).to(orig_dtype)


def l2norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
    return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps)


def chunk_gated_delta_rule(
    query: torch.Tensor,
    key: torch.Tensor,
    value: torch.Tensor,
    g: torch.Tensor,
    beta: torch.Tensor,
    chunk_size: int = 32,
    initial_state: torch.Tensor | None = None,
    output_final_state: bool = False,
) -> tuple[torch.Tensor, torch.Tensor | None]:
    """Exact chunkwise UT-transform gated delta rule via unit-lower-triangular solves (autocast disabled)."""
    orig_dtype = query.dtype
    work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
    B, T, Hk, dk = query.shape
    Hv = value.shape[2]
    dv = value.shape[3]
    with torch.amp.autocast(device_type=query.device.type, enabled=False):
        if Hk != Hv:
            rep = Hv // Hk
            query = query.repeat_interleave(rep, dim=2)
            key = key.repeat_interleave(rep, dim=2)

        q = l2norm(query.transpose(1, 2).to(work_dtype), dim=-1) * (dk ** -0.5)
        k = l2norm(key.transpose(1, 2).to(work_dtype), dim=-1)
        v = value.transpose(1, 2).to(work_dtype)
        bt = beta.transpose(1, 2).to(work_dtype)
        gt = g.transpose(1, 2).to(work_dtype)

        if T == 0:
            out = v.transpose(1, 2).to(orig_dtype)
            return out, initial_state if output_final_state else None

        pad = (chunk_size - T % chunk_size) % chunk_size
        if pad > 0:
            q = F.pad(q, (0, 0, 0, pad))
            k = F.pad(k, (0, 0, 0, pad))
            v = F.pad(v, (0, 0, 0, pad))
            bt = F.pad(bt, (0, pad))
            gt = F.pad(gt, (0, pad))
        nc = (T + pad) // chunk_size

        vb = v * bt.unsqueeze(-1)
        kb = k * bt.unsqueeze(-1)
        q, k, kb, vb = [x.reshape(B, Hv, nc, chunk_size, x.shape[-1]) for x in (q, k, kb, vb)]
        gt = gt.reshape(B, Hv, nc, chunk_size)

        upper_mask = torch.ones(chunk_size, chunk_size, dtype=torch.bool, device=query.device).triu(1)
        cd = gt.cumsum(dim=-1)
        pw = (cd.unsqueeze(-1) - cd.unsqueeze(-2)).masked_fill(upper_mask, float("-inf")).exp()
        ut = (kb @ k.transpose(-1, -2)) * pw
        intra = (q @ k.transpose(-1, -2)) * pw
        dkb = kb * cd.exp().unsqueeze(-1)

        new_v = torch.linalg.solve_triangular(ut, vb, upper=False, unitriangular=True)
        k_cd = torch.linalg.solve_triangular(ut, dkb, upper=False, unitriangular=True)

        q_dec = q * cd.exp().unsqueeze(-1)
        k_dec = k * (cd[..., -1:] - cd).exp().unsqueeze(-1)
        c_dec = cd[..., -1].exp()[..., None, None]

        state = (
            torch.zeros(B, Hv, dk, dv, dtype=work_dtype, device=query.device)
            if initial_state is None
            else initial_state.to(work_dtype).clone()
        )
        out_chunks = []
        for idx in range(nc):
            vn = new_v[:, :, idx] - k_cd[:, :, idx] @ state
            out_chunks.append(q_dec[:, :, idx] @ state + intra[:, :, idx] @ vn)
            state = state * c_dec[:, :, idx] + k_dec[:, :, idx].transpose(-1, -2) @ vn

        out = torch.stack(out_chunks, dim=2).reshape(B, Hv, nc * chunk_size, dv)[:, :, :T, :].transpose(1, 2).to(orig_dtype)
        return out, (state if output_final_state else None)


def step_gated_delta_rule(
    q: torch.Tensor,
    k: torch.Tensor,
    v: torch.Tensor,
    g: torch.Tensor,
    beta: torch.Tensor,
    state: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Single-step exact streaming update matching chunk_gated_delta_rule (CUDA-Graph safe!)."""
    orig_dtype = q.dtype
    work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
    Hk, dk = q.shape[-2], q.shape[-1]
    Hv = v.shape[-2]
    with torch.amp.autocast(device_type=q.device.type, enabled=False):
        if Hk != Hv:
            rep = Hv // Hk
            q = q.repeat_interleave(rep, dim=-2)
            k = k.repeat_interleave(rep, dim=-2)
        qf = l2norm(q.to(work_dtype), dim=-1) * (dk ** -0.5)
        kf = l2norm(k.to(work_dtype), dim=-1)
        vf = v.to(work_dtype)
        gf = g.to(work_dtype)
        bf = beta.to(work_dtype)

        st = state.to(work_dtype) * gf.exp()[..., None, None]
        kv_mem = (st * kf.unsqueeze(-1)).sum(dim=-2)
        delta = (vf - kv_mem) * bf.unsqueeze(-1)
        st = st + kf.unsqueeze(-1) * delta.unsqueeze(-2)
        out = (st * qf.unsqueeze(-1)).sum(dim=-2)
        return out.to(orig_dtype), st


def build_rope_cache(seq_len: int, rotary_dim: int, base: float, device: torch.device, dtype: torch.dtype, offset: int = 0):
    work_dtype = torch.float64 if dtype == torch.float64 else torch.float32
    inv_freq = 1.0 / (base ** (torch.arange(0, rotary_dim, 2, dtype=work_dtype, device=device) / rotary_dim))
    pos = torch.arange(offset, offset + seq_len, dtype=work_dtype, device=device)
    freqs = torch.outer(pos, inv_freq)
    emb = torch.cat((freqs, freqs), dim=-1)
    return emb.cos().to(dtype).unsqueeze(0), emb.sin().to(dtype).unsqueeze(0)


def apply_rope(q: torch.Tensor, k: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    rdim = cos.shape[-1]
    c = cos.unsqueeze(1)
    s = sin.unsqueeze(1)

    def _rot(x: torch.Tensor) -> torch.Tensor:
        x1, x2 = x[..., : rdim // 2], x[..., rdim // 2 : rdim]
        xr = torch.cat((-x2, x1), dim=-1)
        x_rot = x[..., :rdim] * c + xr * s
        return x_rot if rdim == x.shape[-1] else torch.cat((x_rot, x[..., rdim:]), dim=-1)

    return _rot(q), _rot(k)


def eim1_slow_clock_slack_diagnostic(release_positions: list[int], frame_size: int = 4) -> dict[str, Any]:
    """Compute exact EIM-1 pipeline slack grid for rigid/dynamic slow-clock schedules."""
    if len(release_positions) < 2:
        return {
            "n_releases": len(release_positions),
            "min_gap": None,
            "max_gap": None,
            "slack_grid": {},
            "shared_port_unroll_penalty": {f"B{b}_P1_L1": float(16 * (b - 1)) for b in (2, 3, 4)},
        }
    gaps = [b - a for a, b in zip(release_positions[:-1], release_positions[1:])]
    min_gap = min(gaps)
    max_gap = max(gaps)
    slack_grid: dict[str, int] = {}
    for B_buf in (2, 3, 4):
        for L_lat in (4, 8, 12):
            worst_span = frame_size * (B_buf - 1) + min_gap
            slack_grid[f"B{B_buf}_L{L_lat}"] = int(worst_span - L_lat - 1)
    return {
        "n_releases": len(release_positions),
        "min_gap": int(min_gap),
        "max_gap": int(max_gap),
        "slack_grid": slack_grid,
        "shared_port_unroll_penalty": {f"B{b}_P1_L1": float(16 * (b - 1)) for b in (2, 3, 4)},
    }


# ---------------------------------------------------------------------------
# 1. Clustered Centroid Exact-Pruning Archive (B1, B2, B3, B4, B7 Hardened!)
# ---------------------------------------------------------------------------


class ClusteredCertifiedArchive:
    """Strictly causal multi-head streaming KV archive with overflow/underflow-free FP64 enclosures.

    Soundness Guarantees (B1, B2, B3, B4, B7):
      - All norms (v_max, q_norm, ball_rho) use safe_l2_norm_upper (scaled; zero underflow/overflow).
      - All dot bounds (box, ball, retained lower bounds) use safe_dot_bounds (scaled Higham +
        subnormal + double nextafter; defeats BF16 2^65 cancellation & 1e-200 / +-1e200 extremes).
      - Any non-finite enclosure, lower bound, or mass immediately aborts pruning (fail-closed dense
        fallback + last_cert_ok = False).
      - Token pruning denominator is Hq * total_tokens (ALL valid causal tokens incl. live tail &
        chronological remainder; excludes only synthetic null).
      - build_prefill_clusters resets EVERY tensor, bound, count, telemetry field, and v_max.
    """

    def __init__(self, k_null: torch.Tensor, v_null: torch.Tensor, n_clusters: int = 128, n_iters: int = 6):
        require(k_null.ndim == 2 and v_null.ndim == 2, f"Expected (H, dk)/(H, dv), got {k_null.shape}/{v_null.shape}")
        require(k_null.shape[0] == v_null.shape[0], "Null key/value head count mismatch")
        self.H, self.dk = int(k_null.shape[0]), int(k_null.shape[1])
        self.dv = int(v_null.shape[1])
        self.n_clusters_target = int(n_clusters)
        self.n_iters = int(n_iters)
        self.work_dtype = torch.float64 if k_null.dtype == torch.float64 else torch.float32
        self.device = k_null.device

        # R2-4 Fix: Clone null inputs so external mutations NEVER alias internal archive null keys/values!
        self.k_null = k_null.to(self.work_dtype).clone()  # (H, dk)
        self.v_null = v_null.to(self.work_dtype).clone()  # (H, dv)
        # R2-7 Fix: Pre-allocate reusable device constants & head-index tensors ONCE (0 host transfers during decode!)
        self._true_t: torch.Tensor = torch.tensor(True, dtype=torch.bool, device=self.device)
        self._zero_f64_t: torch.Tensor = torch.tensor(0.0, dtype=torch.float64, device=self.device)
        self._zero_i64_t: torch.Tensor = torch.tensor(0, dtype=torch.long, device=self.device)
        self._head_idx_cache: dict[tuple[int, ...], torch.Tensor] = {}
        if self.H >= 2:
            self._head_idx_cache[(0, 1)] = torch.tensor([0, 1], dtype=torch.long, device=self.device)
        self._head_idx_cache[tuple(range(self.H))] = torch.arange(self.H, dtype=torch.long, device=self.device)
        self._reset_state_to_null()

    def _resolve_head_idx(self, head_indices: list[int] | tuple[int, ...] | None) -> torch.Tensor | None:
        if head_indices is None:
            return None
        key = tuple(head_indices)
        t = self._head_idx_cache.get(key)
        if t is None:
            t = torch.tensor(key, dtype=torch.long, device=self.device)
            self._head_idx_cache[key] = t
        return t

    def _reset_state_to_null(self) -> None:
        """B7 + R2-7 Fix: Unconditionally reset all cluster state, tail, device telemetry, and v_max_t."""
        self.v_max_t: torch.Tensor = safe_l2_norm_upper(self.v_null.detach(), dim=-1).amax()
        self.n_clusters: int = 0
        self.k_clus: torch.Tensor | None = None      # (H, C, M, dk) FP64
        self.v_clus: torch.Tensor | None = None      # (H, C, M, dv) FP64
        self.clus_mask: torch.Tensor | None = None   # (H, C, M) bool
        self.clus_counts: torch.Tensor | None = None  # (H, C) FP64
        self.box_lo: torch.Tensor | None = None      # (H, C, dk) FP64
        self.box_hi: torch.Tensor | None = None      # (H, C, dk) FP64
        self.ball_mu: torch.Tensor | None = None     # (H, C, dk) FP64
        self.ball_rho: torch.Tensor | None = None    # (H, C) FP64
        self.clustered_tokens: int = 0
        self.tail_k: list[torch.Tensor] = []
        self.tail_v: list[torch.Tensor] = []
        self.total_tokens: int = 0
        self.last_pruned_tokens: int = 0
        self.last_total_causal_tokens: int = 0
        self.last_pruned_clusters: int = 0
        self.last_total_clusters: int = 0
        self.last_cert_ok: bool = True
        self.last_cert_ok_t: torch.Tensor = self._true_t
        self.last_pruned_tokens_t: torch.Tensor = self._zero_f64_t
        self.last_pruned_clusters_t: torch.Tensor = self._zero_i64_t
        self.last_m_lb: torch.Tensor | None = None
        self.last_m_lb_cluster_mask: torch.Tensor | None = None
        self.last_ub: torch.Tensor | None = None
        self.last_kept_cluster_mask: torch.Tensor | None = None

    @property
    def v_max(self) -> float:
        return float(self.v_max_t.item())

    def clone(self) -> "ClusteredCertifiedArchive":
        dup = ClusteredCertifiedArchive(self.k_null.clone(), self.v_null.clone(), self.n_clusters_target, self.n_iters)
        dup.v_max_t = self.v_max_t.clone()
        dup.n_clusters = self.n_clusters
        dup.k_clus = None if self.k_clus is None else self.k_clus.clone()
        dup.v_clus = None if self.v_clus is None else self.v_clus.clone()
        dup.clus_mask = None if self.clus_mask is None else self.clus_mask.clone()
        dup.clus_counts = None if self.clus_counts is None else self.clus_counts.clone()
        dup.box_lo = None if self.box_lo is None else self.box_lo.clone()
        dup.box_hi = None if self.box_hi is None else self.box_hi.clone()
        dup.ball_mu = None if self.ball_mu is None else self.ball_mu.clone()
        dup.ball_rho = None if self.ball_rho is None else self.ball_rho.clone()
        dup.clustered_tokens = self.clustered_tokens
        dup.tail_k = [t.clone() for t in self.tail_k]
        dup.tail_v = [t.clone() for t in self.tail_v]
        dup.total_tokens = self.total_tokens
        dup.last_cert_ok = self.last_cert_ok
        dup.last_cert_ok_t = self.last_cert_ok_t.clone()
        return dup

    def _update_vmax_from_tensor(self, v_tensor: torch.Tensor) -> None:
        """R2-7 Fix: Pure on-device v_max update (ZERO .item() host sync!)."""
        vn_t = safe_l2_norm_upper(v_tensor.detach(), dim=-1).amax()
        nan_t = torch.full_like(self.v_max_t, float("nan"))
        self.v_max_t = torch.where(
            torch.isfinite(self.v_max_t) & torch.isfinite(vn_t),
            torch.maximum(self.v_max_t, vn_t),
            nan_t,
        )

    def _compute_enclosures_from_padded(
        self,
        k_clus64: torch.Tensor,
        v_clus64: torch.Tensor,
        mask: torch.Tensor,
    ) -> None:
        """B1 + R2-1 Fix: Overflow/underflow-free FP64 box + stored-center ball enclosures.

        Computes distance to the ACTUAL stored FP64 center mu64, and disables the ball enclosure
        (setting rho = NaN while keeping the exact box enclosure active!) whenever cluster scale
        lies in the subnormal rounding regime (< TINY64 / EPS64) or near-overflow (> 1e300).
        """
        H, C, M, dk = k_clus64.shape
        counts = mask.to(torch.float64).sum(dim=-1)  # (H, C)
        nonempty = counts > 0.0
        m_exp = mask.unsqueeze(-1)
        fin_k = torch.where(m_exp, torch.isfinite(k_clus64), torch.ones_like(m_exp)).all(dim=(2, 3))

        pos_inf = torch.full_like(k_clus64, float("inf"))
        neg_inf = torch.full_like(k_clus64, float("-inf"))
        box_lo = torch.where(m_exp, k_clus64, pos_inf).amin(dim=2)
        box_hi = torch.where(m_exp, k_clus64, neg_inf).amax(dim=2)
        box_lo = torch.where(nonempty.unsqueeze(-1), box_lo, torch.zeros_like(box_lo))
        box_hi = torch.where(nonempty.unsqueeze(-1), box_hi, torch.zeros_like(box_hi))

        k_clean = torch.where(m_exp & fin_k[:, :, None, None], k_clus64, torch.zeros_like(k_clus64))
        s_c = k_clean.abs().amax(dim=(2, 3), keepdim=True)  # (H, C, 1, 1)
        s_c_2d = s_c.squeeze(-1).squeeze(-1)  # (H, C)
        s_safe = torch.where(s_c > 0.0, s_c, torch.ones_like(s_c))
        k_scaled = k_clean / s_safe
        mu_scaled = k_scaled.sum(dim=2) / counts.clamp_min(1.0).unsqueeze(-1)  # (H, C, dk)
        mu64 = mu_scaled * s_c.squeeze(2)

        # R2-1 Fix: Ball enclosure valid ONLY when s_c == 0 (all-zero cluster) OR strictly in normal domain
        # [TINY64 / EPS64, 1e300] where actual (k_i - mu64) subtraction has exact normal Higham bound!
        normal_min = TINY64 / EPS64
        ball_domain_ok = fin_k & ((s_c_2d == 0.0) | ((s_c_2d >= normal_min) & (s_c_2d <= 1e300)))
        diff_actual = torch.where(
            m_exp & ball_domain_ok[:, :, None, None],
            k_clean - mu64.unsqueeze(2),
            torch.zeros_like(k_clean),
        )
        rho_raw = safe_l2_norm_upper(diff_actual, dim=-1).amax(dim=-1)  # (H, C)
        sub_err_pad = 4.0 * math.sqrt(float(dk)) * EPS64 * (s_c_2d + mu64.abs().amax(dim=-1))
        rho_pad = rho_raw + sub_err_pad
        inf_2d = torch.full_like(rho_pad, float("inf"))
        rho_out = torch.nextafter(torch.nextafter(rho_pad, inf_2d), inf_2d)
        rho_out = torch.where(
            nonempty & ball_domain_ok & torch.isfinite(rho_out),
            rho_out,
            torch.where(nonempty, torch.full_like(rho_out, float("nan")), torch.zeros_like(rho_out)),
        )
        mu64 = torch.where(
            nonempty.unsqueeze(-1) & ball_domain_ok.unsqueeze(-1),
            mu64,
            torch.where(nonempty.unsqueeze(-1), torch.full_like(mu64, float("nan")), torch.zeros_like(mu64)),
        )

        self.n_clusters = C
        self.k_clus = k_clus64
        self.v_clus = v_clus64
        self.clus_mask = mask
        self.clus_counts = counts
        self.box_lo = box_lo
        self.box_hi = box_hi
        self.ball_mu = mu64
        self.ball_rho = rho_out
        self.clustered_tokens = int(counts[0].sum().item()) if H > 0 else 0

    def build_prefill_clusters(
        self,
        keys: torch.Tensor,
        vals: torch.Tensor,
        chronological: bool = False,
        block_size: int = 16,
    ) -> None:
        """Deterministically partition prefill keys (H, T, dk) into tight centroid clusters (or fixed blocks)."""
        require(keys.ndim == 3 and vals.ndim == 3, f"Expected 3D keys/vals, got {keys.shape}/{vals.shape}")
        require(keys.shape[0] == self.H and vals.shape[0] == self.H, "Head count mismatch")
        require(keys.shape[1] == vals.shape[1], f"Key/value length mismatch: {keys.shape[1]} != {vals.shape[1]}")
        require(keys.shape[2] == self.dk and vals.shape[2] == self.dv, "Key/value dim mismatch")

        # B7 Fix: Always reset ALL archive state cleanly before rebuilding!
        self._reset_state_to_null()
        T = int(keys.shape[1])
        self.total_tokens = T
        if T == 0:
            return

        with _NoTF32(), torch.amp.autocast(device_type=keys.device.type, enabled=False):
            # R2-4 Fix: Always .clone() to prevent mutable input-tensor aliasing into cached clusters!
            k64 = keys.detach().to(torch.float64).clone()
            v64 = vals.detach().to(torch.float64).clone()
            self._update_vmax_from_tensor(v64)

            if chronological:
                require(block_size >= 1, "block_size must be >= 1")
                n_full = T // block_size
                rem = T - n_full * block_size
                if n_full > 0:
                    kc = k64[:, : n_full * block_size].reshape(self.H, n_full, block_size, self.dk).clone()
                    vc = v64[:, : n_full * block_size].reshape(self.H, n_full, block_size, self.dv).clone()
                    mk = torch.ones(self.H, n_full, block_size, dtype=torch.bool, device=self.device)
                    self._compute_enclosures_from_padded(kc, vc, mk)
                if rem > 0:
                    base = n_full * block_size
                    for i in range(rem):
                        self.tail_k.append(keys[:, base + i].detach().to(self.work_dtype).clone())
                        self.tail_v.append(vals[:, base + i].detach().to(self.work_dtype).clone())
                return

            C = min(self.n_clusters_target, max(1, T // 8))
            if C <= 1:
                kc = k64.unsqueeze(1).clone()
                vc = v64.unsqueeze(1).clone()
                mk = torch.ones(self.H, 1, T, dtype=torch.bool, device=self.device)
                self._compute_enclosures_from_padded(kc, vc, mk)
                return

            # Overflow/underflow-safe unit normalization for spherical K-means (B1!)
            k_scale = k64.abs().amax(dim=-1, keepdim=True)
            k_s_safe = torch.where(k_scale > 0.0, k_scale, torch.ones_like(k_scale))
            k_u = k64 / k_s_safe
            k_unit = l2norm(k_u, dim=-1, eps=1e-30)
            k_unit = torch.where(torch.isfinite(k_unit), k_unit, torch.zeros_like(k_unit))

            init_idx = torch.linspace(0, T - 1, steps=C, device=self.device).long()
            centroids = k_unit[:, init_idx, :].clone()  # (H, C, dk)
            assign = torch.zeros(self.H, T, dtype=torch.long, device=self.device)
            for _ in range(self.n_iters):
                sims = torch.matmul(k_unit, centroids.transpose(-1, -2))  # (H, T, C)
                assign = sims.argmax(dim=-1)
                one_hot = F.one_hot(assign, num_classes=C).to(torch.float64)
                cnt = one_hot.sum(dim=1).unsqueeze(-1)
                sums = torch.matmul(one_hot.transpose(-1, -2), k_unit)
                has = cnt > 0.0
                centroids = torch.where(has, l2norm(sums, dim=-1, eps=1e-30), centroids)

            counts_hc = F.one_hot(assign, num_classes=C).sum(dim=1)  # (H, C)
            m_max = max(1, int(counts_hc.max().item()))
            k_pad = torch.zeros(self.H, C, m_max, self.dk, dtype=torch.float64, device=self.device)
            v_pad = torch.zeros(self.H, C, m_max, self.dv, dtype=torch.float64, device=self.device)
            mask = torch.zeros(self.H, C, m_max, dtype=torch.bool, device=self.device)

            for h in range(self.H):
                sorted_c, perm = assign[h].sort(stable=True)
                c_cnt = counts_hc[h]
                c_starts = torch.cumsum(c_cnt, dim=0) - c_cnt
                local_pos = torch.arange(T, device=self.device) - c_starts[sorted_c]
                k_pad[h, sorted_c, local_pos] = k64[h, perm]
                v_pad[h, sorted_c, local_pos] = v64[h, perm]
                mask[h, sorted_c, local_pos] = True

            self._compute_enclosures_from_padded(k_pad, v_pad, mask)

    def push_step(self, k_t: torch.Tensor, v_t: torch.Tensor) -> None:
        """Append 1 live decode token (H, dk), (H, dv) to the unclustered tail (cloned to prevent aliasing)."""
        kf = k_t.to(self.work_dtype).clone()
        vf = v_t.to(self.work_dtype).clone()
        self.tail_k.append(kf)
        self.tail_v.append(vf)
        self._update_vmax_from_tensor(vf)
        self.total_tokens += 1

    def certified_error_bound(
        self,
        delta: float,
        out_dtype: torch.dtype | None = None,
        compare_both_cast: bool = False,
    ) -> float:
        """B1 + B3 + R2-2 Fix: Outward-rounded error certificate scaling FP64 accumulation with attention length N."""
        v_max_f = self.v_max
        if not (math.isfinite(delta) and 0.0 <= delta <= 1.0 and math.isfinite(v_max_f)):
            return float("nan")
        n_tok = max(1, self.total_tokens + 1)
        if float(n_tok) * EPS64 >= 0.01:
            return float("nan")
        gamma_n = (float(n_tok) * EPS64) / (1.0 - float(n_tok) * EPS64)
        dt = self.work_dtype if out_dtype is None else out_dtype
        f_out = torch.finfo(dt)
        sqrt_dv_up = math.nextafter(math.sqrt(float(self.dv)), math.inf)
        # R2-2 Fix: Scale FP64 softmax + value reduction forward-error allowance with attention length N!
        acc_slack = (32.0 * float(self.dk + self.dv) * EPS64 + 16.0 * gamma_n * sqrt_dv_up) * v_max_f + sqrt_dv_up * TINY64
        n_casts = 2.0 if compare_both_cast else 1.0
        cast_slack = (
            n_casts * (0.5 * float(f_out.eps) * sqrt_dv_up * v_max_f + sqrt_dv_up * float(f_out.tiny))
            if dt != torch.float64
            else 0.0
        )
        raw = 2.0 * v_max_f * delta + acc_slack + cast_slack
        return math.nextafter(math.nextafter(raw * (1.0 + 16.0 * EPS64), math.inf), math.inf)

    def block_upper_bounds(self, q_scaled: torch.Tensor, head_indices: list[int] | None = None) -> torch.Tensor:
        """B1 Fix: Scaled overflow/underflow-free FP64 sound upper bound ub[h, c] >= max_{i in c} q_h . k_{h,i}."""
        if self.n_clusters == 0:
            return q_scaled.new_empty(q_scaled.shape[0], 0, dtype=torch.float64)
        require(
            self.box_lo is not None and self.box_hi is not None
            and self.ball_mu is not None and self.ball_rho is not None and self.clus_counts is not None,
            "Cluster cache uninitialized",
        )
        if head_indices is None:
            lo, hi, mu, rho, cnt = self.box_lo, self.box_hi, self.ball_mu, self.ball_rho, self.clus_counts
        else:
            idx = self._resolve_head_idx(head_indices)
            require(idx is not None, "head_indices resolution failed")
            lo, hi, mu, rho, cnt = self.box_lo[idx], self.box_hi[idx], self.ball_mu[idx], self.ball_rho[idx], self.clus_counts[idx]

        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)  # (Hq, dk)
            q_exp = q64.unsqueeze(1)  # (Hq, 1, dk)

            # 1. Sound Box Upper Bound: exact real corner k_corner = hi if q >= 0 else lo
            k_corner = torch.where(q_exp >= 0.0, hi, lo)  # (Hq, C, dk)
            _, u_box = safe_dot_bounds(q_exp, k_corner, dim=-1)  # (Hq, C)

            # 2. Sound Ball Upper Bound: safe_dot_upper(q, mu) + safe_l2_norm_upper(q) * rho
            _, dot_mu_up = safe_dot_bounds(q_exp, mu, dim=-1)  # (Hq, C)
            q_norm_up = safe_l2_norm_upper(q64, dim=-1, keepdim=True)  # (Hq, 1)
            rad_term = q_norm_up * rho  # (Hq, C)
            pos_inf = torch.full_like(rad_term, float("inf"))
            u_ball_raw = dot_mu_up + torch.nextafter(rad_term, pos_inf)
            u_ball = torch.nextafter(torch.nextafter(u_ball_raw, pos_inf), pos_inf)

            # Combine ONLY finite valid enclosures; if BOTH fail, leave NaN (triggers fail-closed dense fallback!)
            box_ok = torch.isfinite(u_box)
            ball_ok = torch.isfinite(u_ball)
            ub = torch.where(
                box_ok & ball_ok,
                torch.minimum(u_box, u_ball),
                torch.where(box_ok, u_box, torch.where(ball_ok, u_ball, torch.full_like(u_box, float("nan")))),
            )
            ub = torch.where(cnt > 0.0, ub, torch.full_like(ub, float("-inf")))
            return ub

    @staticmethod
    def _rigorous_logsumexp_lower(dot_lb: torch.Tensor, valid_mask: torch.Tensor) -> torch.Tensor:
        """B2 Fix: Rigorous downward-enclosed lower bound on log(sum_{i valid} exp(x_i)) given dot_lb <= x_i."""
        # dot_lb: (Hq, N), valid_mask: (Hq, N) bool
        has_any = valid_mask.any(dim=-1, keepdim=True)
        fin_valid = torch.where(valid_mask, torch.isfinite(dot_lb), torch.ones_like(valid_mask)).all(dim=-1, keepdim=True)
        ok = has_any & fin_valid
        masked_lb = torch.where(valid_mask & ok, dot_lb, torch.full_like(dot_lb, float("-inf")))
        l_max = masked_lb.amax(dim=-1, keepdim=True)  # exact, zero rounding!
        n_valid = valid_mask.to(torch.float64).sum(dim=-1, keepdim=True).clamp_min(1.0)
        # Every valid term satisfies exp(dot_lb - l_max) in [0, 1]; drop tiny negative shifts safely
        diff = torch.where(valid_mask & ok, (masked_lb - l_max).clamp_min(-745.0), torch.full_like(dot_lb, -1000.0))
        terms = torch.where(valid_mask & ok, torch.exp(diff), torch.zeros_like(dot_lb))
        # Downward rounding of exp & sum; exact sum is >= 1.0 since at least one slot attains l_max!
        s_raw = terms.sum(dim=-1, keepdim=True)
        s_lb = (s_raw * (1.0 - (4.0 * n_valid + 8.0) * EPS64)).clamp_min(1.0)
        log_s = torch.log(s_lb)
        log_s_lb = (log_s * (1.0 - 4.0 * EPS64) - 4.0 * EPS64).clamp_min(0.0)
        m_raw = l_max + log_s_lb - 4.0 * EPS64 * l_max.abs()
        neg_inf = torch.full_like(m_raw, float("-inf"))
        m_lb = torch.nextafter(torch.nextafter(m_raw, neg_inf), neg_inf)
        return torch.where(ok & torch.isfinite(m_lb), m_lb, torch.full_like(m_lb, float("nan")))

    def _dense_query_fp64(
        self,
        q64: torch.Tensor,
        base_k64: torch.Tensor,
        base_v64: torch.Tensor,
        kc: torch.Tensor | None,
        vc: torch.Tensor | None,
        mk: torch.Tensor | None,
    ) -> torch.Tensor:
        Hq = q64.shape[0]
        if kc is None or vc is None or mk is None:
            sc = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1)
            probs = F.softmax(sc, dim=-1)
            return (probs.unsqueeze(1) @ base_v64).squeeze(1)
        C, M = kc.shape[1], kc.shape[2]
        flat_k = kc.reshape(Hq, C * M, self.dk)
        flat_v = vc.reshape(Hq, C * M, self.dv)
        flat_m = mk.reshape(Hq, C * M)
        sc_b = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1)
        sc_c = (q64.unsqueeze(1) @ flat_k.transpose(-1, -2)).squeeze(1).masked_fill(~flat_m, float("-inf"))
        probs = F.softmax(torch.cat((sc_b, sc_c), dim=-1), dim=-1)
        nb = base_k64.shape[1]
        return (probs[:, :nb].unsqueeze(1) @ base_v64).squeeze(1) + (probs[:, nb:].unsqueeze(1) @ flat_v).squeeze(1)

    @staticmethod
    def _log_delta_lower(delta: float) -> float:
        ld = math.log(delta)
        return math.nextafter(math.nextafter(ld - 8.0 * EPS64 * (abs(ld) + 1.0), -math.inf), -math.inf)

    @staticmethod
    def _rigorous_log_cluster_terms_upper(
        ub: torch.Tensor,
        cnt: torch.Tensor,
        m_lb: torch.Tensor,
        mask: torch.Tensor,
    ) -> torch.Tensor:
        """R2-3 Fix: Upward-rounded log(|c| * exp(ub - m_lb)) = log(|c|) + ub - m_lb (ZERO subnormal underflow!)."""
        pos_inf = torch.full_like(ub, float("inf"))
        neg_inf = torch.full_like(ub, float("-inf"))
        lc = torch.log(cnt.clamp_min(1.0))
        lc_up = torch.nextafter(lc * (1.0 + 4.0 * EPS64) + 4.0 * EPS64, pos_inf)
        raw_l = lc_up + (ub - m_lb)
        pad_l = 8.0 * EPS64 * (lc_up.abs() + ub.abs() + m_lb.abs() + 1.0)
        l_up = torch.nextafter(torch.nextafter(raw_l + pad_l, pos_inf), pos_inf)
        return torch.where(mask, l_up, neg_inf)

    @classmethod
    def _rigorous_log_suffix_upper(
        cls,
        ub_sorted: torch.Tensor,
        cnt_sorted: torch.Tensor,
        m_lb: torch.Tensor,
    ) -> torch.Tensor:
        """R2-3 Fix: Rigorous log-domain upper bound on log(sum_{j > k} |c_j| exp(ub_j - m_lb))."""
        Hq, C = ub_sorted.shape
        nonempty = cnt_sorted > 0.0
        l_up = cls._rigorous_log_cluster_terms_upper(ub_sorted, cnt_sorted, m_lb, nonempty)  # (Hq, C)
        pos_inf = torch.full((Hq, C), float("inf"), dtype=torch.float64, device=ub_sorted.device)
        neg_inf = torch.full((Hq, C), float("-inf"), dtype=torch.float64, device=ub_sorted.device)

        idx = torch.arange(C, device=ub_sorted.device)
        suf_tri = idx.unsqueeze(0) >= idx.unsqueeze(1)  # (C, C): row s selects j >= s
        valid = suf_tri.unsqueeze(0) & nonempty.unsqueeze(1)  # (Hq, C, C)
        has_any = valid.any(dim=-1)  # (Hq, C)
        l_mat = torch.where(valid, l_up.unsqueeze(1), torch.full((Hq, C, C), float("-inf"), dtype=torch.float64, device=ub_sorted.device))
        l_max = l_mat.amax(dim=-1, keepdim=True)  # (Hq, C, 1)
        any_nan = torch.where(valid, torch.isnan(l_mat), torch.zeros_like(valid)).any(dim=-1)
        any_pos_inf = torch.where(valid, l_mat == float("inf"), torch.zeros_like(valid)).any(dim=-1)

        shift = torch.where(valid & (~any_nan.unsqueeze(-1)) & (~any_pos_inf.unsqueeze(-1)), l_mat - l_max, torch.full_like(l_mat, -1000.0))
        # Explicit +TINY64 inside exp_up bounds ANY underflowed exp(shift) < 2^-1074 upward!
        exp_up = torch.where(valid, torch.exp(shift.clamp_min(-745.0)) * (1.0 + 8.0 * EPS64) + TINY64, torch.zeros_like(l_mat))
        s_up = exp_up.sum(dim=-1) * (1.0 + 4.0 * float(C) * EPS64)
        log_s_up = torch.log(s_up.clamp_min(1.0)) * (1.0 + 4.0 * EPS64) + 4.0 * EPS64
        lm_sq = l_max.squeeze(-1)
        log_suf_raw = lm_sq + log_s_up + 4.0 * EPS64 * (lm_sq.abs() + 1.0)
        log_suf = torch.nextafter(torch.nextafter(log_suf_raw, pos_inf), pos_inf)
        log_suf = torch.where(has_any, log_suf, neg_inf)
        log_suf = torch.where(any_pos_inf, pos_inf, log_suf)
        log_suf = torch.where(any_nan, torch.full_like(log_suf, float("nan")), log_suf)
        return torch.cat((log_suf[:, 1:], torch.full((Hq, 1), float("-inf"), dtype=torch.float64, device=ub_sorted.device)), dim=-1)

    @classmethod
    def _rigorous_log_subset_upper(
        cls,
        ub: torch.Tensor,
        cnt: torch.Tensor,
        subset_mask: torch.Tensor,
        m_lb: torch.Tensor,
    ) -> torch.Tensor:
        """R2-4 Fix: Independent log-domain upper bound on dropped probability mass for an arbitrary cluster subset."""
        Hq, C = ub.shape
        l_up = cls._rigorous_log_cluster_terms_upper(ub, cnt, m_lb, subset_mask)
        has_any = subset_mask.any(dim=-1)  # (Hq,)
        any_nan = torch.where(subset_mask, torch.isnan(l_up), torch.zeros_like(subset_mask)).any(dim=-1)
        any_pos_inf = torch.where(subset_mask, l_up == float("inf"), torch.zeros_like(subset_mask)).any(dim=-1)
        l_max = l_up.amax(dim=-1, keepdim=True)  # (Hq, 1)
        shift = torch.where(subset_mask & (~any_nan.unsqueeze(-1)) & (~any_pos_inf.unsqueeze(-1)), l_up - l_max, torch.full_like(l_up, -1000.0))
        exp_up = torch.where(subset_mask, torch.exp(shift.clamp_min(-745.0)) * (1.0 + 8.0 * EPS64) + TINY64, torch.zeros_like(l_up))
        s_up = exp_up.sum(dim=-1) * (1.0 + 4.0 * float(C) * EPS64)
        log_s_up = torch.log(s_up.clamp_min(1.0)) * (1.0 + 4.0 * EPS64) + 4.0 * EPS64
        lm_sq = l_max.squeeze(-1)
        pos_inf = torch.full((Hq,), float("inf"), dtype=torch.float64, device=ub.device)
        neg_inf = torch.full((Hq,), float("-inf"), dtype=torch.float64, device=ub.device)
        raw = lm_sq + log_s_up + 4.0 * EPS64 * (lm_sq.abs() + 1.0)
        res = torch.nextafter(torch.nextafter(raw, pos_inf), pos_inf)
        res = torch.where(has_any, res, neg_inf)
        res = torch.where(any_pos_inf, pos_inf, res)
        return torch.where(any_nan, torch.full_like(res, float("nan")), res)

    def query(
        self,
        q_scaled: torch.Tensor,
        delta: float = 0.0,
        min_keep_clusters: int = 2,
        head_indices: list[int] | None = None,
        sync_telemetry: bool = True,
    ) -> torch.Tensor:
        """Query selected heads with exact FP64 dense or ZERO-HOST-SYNC branchless certified-sparse pruning (R2-1..R2-4, R2-7)."""
        orig_dtype = q_scaled.dtype
        Hq = int(q_scaled.shape[0])
        if head_indices is None:
            require(Hq == self.H, f"Expected {self.H} query heads, got {Hq}")
            h_idx = None
            k_null_sub, v_null_sub = self.k_null, self.v_null
        else:
            require(Hq == len(head_indices), "head_indices length mismatch")
            h_idx = self._resolve_head_idx(head_indices)
            require(h_idx is not None, "head_indices resolution failed")
            k_null_sub, v_null_sub = self.k_null[h_idx], self.v_null[h_idx]

        # B4 + R2-7 Fix: Full causal denominator ALWAYS equals Hq * self.total_tokens; reuse pre-allocated device constants!
        self.last_total_causal_tokens = Hq * self.total_tokens
        self.last_cert_ok_t = self._true_t
        self.last_m_lb = None
        self.last_m_lb_cluster_mask = None
        self.last_ub = None
        self.last_kept_cluster_mask = None

        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)
            base_k_list = [k_null_sub.to(torch.float64).unsqueeze(1)]
            base_v_list = [v_null_sub.to(torch.float64).unsqueeze(1)]
            if self.tail_k:
                tk = torch.stack(self.tail_k, dim=1).to(torch.float64)
                tv = torch.stack(self.tail_v, dim=1).to(torch.float64)
                if h_idx is not None:
                    tk, tv = tk[h_idx], tv[h_idx]
                base_k_list.append(tk)
                base_v_list.append(tv)
            base_k64 = torch.cat(base_k_list, dim=1)
            base_v64 = torch.cat(base_v_list, dim=1)

            if self.n_clusters == 0 or self.k_clus is None:
                self.last_pruned_tokens_t = self._zero_f64_t
                self.last_pruned_clusters_t = self._zero_i64_t
                if sync_telemetry:
                    self.last_cert_ok = True
                    self.last_pruned_tokens = 0
                    self.last_pruned_clusters = 0
                    self.last_total_clusters = 0
                return self._dense_query_fp64(q64, base_k64, base_v64, None, None, None).to(orig_dtype)

            kc = self.k_clus if h_idx is None else self.k_clus[h_idx]
            vc = self.v_clus if h_idx is None else self.v_clus[h_idx]
            mk = self.clus_mask if h_idx is None else self.clus_mask[h_idx]
            cnt = self.clus_counts if h_idx is None else self.clus_counts[h_idx]
            require(kc is not None and vc is not None and mk is not None and cnt is not None, "cache")

            if delta <= 0.0 or self.n_clusters <= min_keep_clusters:
                self.last_kept_cluster_mask = cnt > 0.0
                self.last_pruned_tokens_t = self._zero_f64_t
                self.last_pruned_clusters_t = self._zero_i64_t
                if sync_telemetry:
                    self.last_cert_ok = True
                    self.last_pruned_tokens = 0
                    self.last_pruned_clusters = 0
                    self.last_total_clusters = int((cnt > 0.0).sum().item())
                return self._dense_query_fp64(q64, base_k64, base_v64, kc, vc, mk).to(orig_dtype)

            require(math.isfinite(delta) and 0.0 < delta <= 1.0, f"delta must be in (0, 1], got {delta}")

            # B1 + R2-1 + R2-7 Fix: Pure on-device bounds & branchless fail-closed certification checks!
            ub = self.block_upper_bounds(q64, head_indices=head_indices)  # (Hq, C)
            self.last_ub = ub
            nonempty_mask = cnt > 0.0
            ub_fin = torch.where(nonempty_mask, torch.isfinite(ub), torch.ones_like(nonempty_mask)).all()
            in_fin = torch.isfinite(self.v_max_t) & torch.isfinite(q64).all()

            ub_sort_in = torch.where(nonempty_mask & torch.isfinite(ub), ub, torch.full_like(ub, float("-inf")))
            ub_sorted, order = ub_sort_in.sort(dim=-1, descending=True)
            cnt_sorted = cnt.gather(1, order)

            # B2 Fix: Rigorous downward-enclosed lower bound m_lb on retained dots (base + top clusters)
            C, M = kc.shape[1], kc.shape[2]
            top_idx, _ = order[:, :min_keep_clusters].sort(dim=-1)
            top_cluster_mask = torch.zeros(Hq, C, dtype=torch.bool, device=self.device).scatter_(1, top_idx, True) & nonempty_mask
            self.last_m_lb_cluster_mask = top_cluster_mask
            top_k = kc.gather(1, top_idx[:, :, None, None].expand(-1, -1, M, self.dk)).reshape(Hq, min_keep_clusters * M, self.dk)
            top_m = (mk & nonempty_mask.unsqueeze(-1)).gather(1, top_idx[:, :, None].expand(-1, -1, M)).reshape(Hq, min_keep_clusters * M)
            ret_k = torch.cat((base_k64, top_k), dim=1)
            ret_m = torch.cat((torch.ones(Hq, base_k64.shape[1], dtype=torch.bool, device=self.device), top_m), dim=1)
            ret_dot_lb, _ = safe_dot_bounds(q64.unsqueeze(1), ret_k, dim=-1)
            m_lb = self._rigorous_logsumexp_lower(ret_dot_lb, ret_m)
            self.last_m_lb = m_lb
            mlb_fin = torch.isfinite(m_lb).all()

            # R2-3 Fix: Log-domain upward dropped-mass bound (immune to exp subnormal underflow!)
            log_drop_if_keep_k = self._rigorous_log_suffix_upper(ub_sorted, cnt_sorted, m_lb)
            drop_ok = ~torch.isnan(log_drop_if_keep_k).any()
            cert_ok_t = in_fin & ub_fin & mlb_fin & drop_ok
            self.last_cert_ok_t = cert_ok_t

            log_delta_lb = self._log_delta_lower(delta)
            need_more = (log_drop_if_keep_k > log_delta_lb) | torch.isnan(log_drop_if_keep_k) | (log_drop_if_keep_k == float("inf"))
            nonempty_per_h = nonempty_mask.sum(dim=-1).clamp_min(1)
            k_counts = (need_more.sum(dim=-1) + 1).clamp(min=min_keep_clusters)
            k_counts = torch.minimum(k_counts, nonempty_per_h)

            c_pos = torch.arange(C, device=self.device).unsqueeze(0)
            kept_sorted = (c_pos < k_counts.unsqueeze(1)) & (cnt_sorted > 0.0)
            # Branchless fail-closed fallback: if cert_ok_t is False, keep ALL nonempty clusters (dense)!
            kept_sorted = torch.where(cert_ok_t, kept_sorted, cnt_sorted > 0.0)
            kept_orig = torch.zeros(Hq, C, dtype=torch.bool, device=self.device).scatter_(1, order, kept_sorted)
            self.last_kept_cluster_mask = kept_orig

            kept_tok_t = torch.where(kept_orig, cnt, torch.zeros_like(cnt)).sum()
            self.last_pruned_tokens_t = cnt.sum() - kept_tok_t
            self.last_pruned_clusters_t = nonempty_mask.sum() - kept_orig.sum()
            if sync_telemetry:
                self.last_cert_ok = bool(cert_ok_t.item())
                self.last_pruned_tokens = int(self.last_pruned_tokens_t.item())
                self.last_pruned_clusters = int(self.last_pruned_clusters_t.item())
                self.last_total_clusters = int(nonempty_mask.sum().item())

            # R2-7 Fix: Zero-host-sync fixed-shape masked cluster attention (ZERO .item() / nonzero!)
            tok_valid = (mk & kept_orig.unsqueeze(-1)).reshape(Hq, C * M)
            flat_k = kc.reshape(Hq, C * M, self.dk)
            flat_v = vc.reshape(Hq, C * M, self.dv)
            sc_base = (q64.unsqueeze(1) @ base_k64.transpose(-1, -2)).squeeze(1)
            sc_sel = (q64.unsqueeze(1) @ flat_k.transpose(-1, -2)).squeeze(1).masked_fill(~tok_valid, float("-inf"))
            probs = F.softmax(torch.cat((sc_base, sc_sel), dim=-1), dim=-1)
            nb = base_k64.shape[1]
            out64 = (probs[:, :nb].unsqueeze(1) @ base_v64).squeeze(1) + (probs[:, nb:].unsqueeze(1) @ flat_v).squeeze(1)
            return out64.to(orig_dtype)

    @torch.no_grad()
    def verify_query_certificate(
        self,
        q_scaled: torch.Tensor,
        y_sparse: torch.Tensor,
        delta: float,
        head_indices: list[int] | None = None,
    ) -> tuple[bool, float]:
        """B3 + R2-4 Fix: Independently verify:
          (1) upper-bound soundness (ub >= exact_max_dot for all nonempty clusters),
          (2) retained-mass lower-bound soundness (last_m_lb <= independent retained m_lb),
          (3) dropped-mass inequality (independent log_drop <= log_delta_lb), and
          (4) numerical FP64-reference output agreement (err <= certified_error_bound).
        """
        if not bool(self.last_cert_ok_t.item()):
            return False, float("inf")
        if not (math.isfinite(delta) and 0.0 <= delta <= 1.0):
            return False, float("inf")
        orig_dtype = q_scaled.dtype
        Hq = int(q_scaled.shape[0])
        if self.last_total_causal_tokens != Hq * self.total_tokens:
            return False, float("inf")
        if self.clustered_tokens + len(self.tail_k) != self.total_tokens:
            return False, float("inf")
        # R2-4 Fix: Independently validate & construct requested head indices (NEVER read shared _head_idx_cache!)
        if head_indices is None:
            if Hq != self.H:
                return False, float("inf")
            h_idx: torch.Tensor | None = None
        else:
            if not isinstance(head_indices, (list, tuple)) or len(head_indices) != Hq:
                return False, float("inf")
            h_list: list[int] = []
            for hi in head_indices:
                if isinstance(hi, bool) or not isinstance(hi, int) or not (0 <= hi < self.H):
                    return False, float("inf")
                h_list.append(hi)
            h_idx = torch.tensor(h_list, dtype=torch.long, device=self.device)
        k_null_sub = self.k_null if h_idx is None else self.k_null[h_idx]
        v_null_sub = self.v_null if h_idx is None else self.v_null[h_idx]

        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)
            base_k_list = [k_null_sub.to(torch.float64).unsqueeze(1)]
            base_v_list = [v_null_sub.to(torch.float64).unsqueeze(1)]
            if self.tail_k:
                tk = torch.stack(self.tail_k, dim=1).to(torch.float64)
                tv = torch.stack(self.tail_v, dim=1).to(torch.float64)
                if h_idx is not None:
                    tk, tv = tk[h_idx], tv[h_idx]
                base_k_list.append(tk)
                base_v_list.append(tv)
            base_k64 = torch.cat(base_k_list, dim=1)
            base_v64 = torch.cat(base_v_list, dim=1)
            if not (
                bool(torch.isfinite(q64).all().item())
                and bool(torch.isfinite(base_k64).all().item())
                and bool(torch.isfinite(base_v64).all().item())
                and bool(torch.isfinite(y_sparse).all().item())
            ):
                return False, float("inf")

            kc = None if self.k_clus is None else (self.k_clus if h_idx is None else self.k_clus[h_idx])
            vc = None if self.v_clus is None else (self.v_clus if h_idx is None else self.v_clus[h_idx])
            mk = None if self.clus_mask is None else (self.clus_mask if h_idx is None else self.clus_mask[h_idx])
            cnt = None if self.clus_counts is None else (self.clus_counts if h_idx is None else self.clus_counts[h_idx])

            if kc is not None:
                if mk is None or cnt is None or vc is None or self.last_kept_cluster_mask is None:
                    return False, float("inf")
                C, M = kc.shape[1], kc.shape[2]
                if tuple(self.last_kept_cluster_mask.shape) != (Hq, C):
                    return False, float("inf")
                # R2-4 Fix: Reject any nonfinite valid clustered key/value!
                if bool((mk.unsqueeze(-1) & (~torch.isfinite(kc))).any().item()) or bool((mk.unsqueeze(-1) & (~torch.isfinite(vc))).any().item()):
                    return False, float("inf")
                # R2-4 Fix: Reconstruct cluster cardinalities independently from clus_mask & verify cached counts + telemetry!
                cnt_indep = mk.to(torch.float64).sum(dim=-1)  # (Hq, C)
                if not bool((cnt == cnt_indep).all().item()):
                    return False, float("inf")
                per_head_tot = cnt_indep.sum(dim=-1)
                if not bool((per_head_tot == float(self.clustered_tokens)).all().item()):
                    return False, float("inf")
                nonempty = cnt_indep > 0.0
                drop_mask = nonempty & (~self.last_kept_cluster_mask)
                exp_pruned = torch.where(drop_mask, cnt_indep, torch.zeros_like(cnt_indep)).sum()
                exp_pruned_c = int(drop_mask.sum().item())
                if not (
                    bool(torch.isfinite(self.last_pruned_tokens_t).item())
                    and float(self.last_pruned_tokens_t.item()) == float(exp_pruned.item())
                    and int(self.last_pruned_clusters_t.item()) == exp_pruned_c
                ):
                    return False, float("inf")

                if self.last_ub is None:
                    if bool(drop_mask.any().item()):
                        return False, float("inf")
                else:
                    if tuple(self.last_ub.shape) != (Hq, C):
                        return False, float("inf")
                    # (1) Standalone independent upper-bound soundness (R2-4 Fix: reject ANY nonfinite valid dot bound!)
                    _, exact_dot_up = _indep_dot_bounds_fp64(q64[:, None, None, :], kc)
                    if bool((mk & (~torch.isfinite(exact_dot_up))).any().item()):
                        return False, float("inf")
                    exact_dot_up_m = exact_dot_up.masked_fill(~mk, float("-inf"))
                    max_tok_up = exact_dot_up_m.amax(dim=-1)
                    if bool((nonempty & ((~torch.isfinite(max_tok_up)) | (~torch.isfinite(self.last_ub)) | (self.last_ub < max_tok_up))).any().item()):
                        return False, float("inf")

                    # (2) Standalone independent retained-mass lower bound (R2-4 Fix: ZERO shared producer helpers!)
                    if self.last_m_lb is None or self.last_m_lb_cluster_mask is None:
                        return False, float("inf")
                    if tuple(self.last_m_lb_cluster_mask.shape) != (Hq, C):
                        return False, float("inf")
                    if not bool(torch.isfinite(self.last_m_lb).all().item()):
                        return False, float("inf")
                    # Subset proof: every cluster in last_m_lb_cluster_mask MUST be nonempty AND actually kept!
                    if bool((self.last_m_lb_cluster_mask & (~(nonempty & self.last_kept_cluster_mask))).any().item()):
                        return False, float("inf")

                    kept_tok_mask = (mk & self.last_kept_cluster_mask.unsqueeze(-1)).reshape(Hq, C * M)
                    all_ret_k = torch.cat((base_k64, kc.reshape(Hq, C * M, self.dk)), dim=1)
                    all_ret_m = torch.cat((torch.ones(Hq, base_k64.shape[1], dtype=torch.bool, device=self.device), kept_tok_mask), dim=1)
                    ret_dot_lb, _ = _indep_dot_bounds_fp64(q64.unsqueeze(1), all_ret_k)
                    if bool((all_ret_m & (~torch.isfinite(ret_dot_lb))).any().item()):
                        return False, float("inf")
                    m_lb_kept_indep = _indep_lse_lower_fp64(ret_dot_lb, all_ret_m)

                    m_lb_top_rows: list[torch.Tensor] = []
                    for h_i in range(Hq):
                        c_ids = torch.nonzero(self.last_m_lb_cluster_mask[h_i], as_tuple=False).squeeze(-1)
                        if c_ids.numel() > 0:
                            tk_h = kc[h_i, c_ids].reshape(1, -1, self.dk)
                            tm_h = mk[h_i, c_ids].reshape(1, -1)
                            rk_h = torch.cat((base_k64[h_i : h_i + 1], tk_h), dim=1)
                            rm_h = torch.cat((torch.ones(1, base_k64.shape[1], dtype=torch.bool, device=self.device), tm_h), dim=1)
                        else:
                            rk_h = base_k64[h_i : h_i + 1]
                            rm_h = torch.ones(1, base_k64.shape[1], dtype=torch.bool, device=self.device)
                        dlb_h, _ = _indep_dot_bounds_fp64(q64[h_i : h_i + 1].unsqueeze(1), rk_h)
                        if bool((rm_h & (~torch.isfinite(dlb_h))).any().item()):
                            return False, float("inf")
                        m_lb_top_rows.append(_indep_lse_lower_fp64(dlb_h, rm_h))
                    m_lb_top_indep = torch.cat(m_lb_top_rows, dim=0)
                    if not (bool(torch.isfinite(m_lb_kept_indep).all().item()) and bool(torch.isfinite(m_lb_top_indep).all().item())):
                        return False, float("inf")
                    m_lb_verified = torch.maximum(m_lb_top_indep, m_lb_kept_indep)
                    if not bool((self.last_m_lb <= m_lb_verified).all().item()):
                        return False, float("inf")

                    # (3) Standalone independent dropped-mass inequality (using ONLY verified cnt_indep & m_lb_verified!)
                    if bool(drop_mask.any().item()):
                        if delta <= 0.0:
                            return False, float("inf")
                        log_drop_indep = _indep_log_drop_upper_fp64(self.last_ub, cnt_indep, drop_mask, m_lb_verified)
                        log_delta_lb = _indep_log_delta_lower_fp64(delta)
                        if bool((torch.isnan(log_drop_indep) | (log_drop_indep > log_delta_lb)).any().item()):
                            return False, float("inf")

            # (4) Completely independent FP64-reference output agreement (ZERO shared producer helpers!)
            v_norms_base = _indep_l2_norm_upper_fp64(base_v64)
            if not bool(torch.isfinite(v_norms_base).all().item()):
                return False, float("inf")
            v_max_indep = float(v_norms_base.amax().item())
            if vc is not None and mk is not None and bool(mk.any().item()):
                v_norms_clus = _indep_l2_norm_upper_fp64(vc)
                if bool((mk & (~torch.isfinite(v_norms_clus))).any().item()):
                    return False, float("inf")
                v_clus_max = float(torch.where(mk, v_norms_clus, torch.zeros_like(v_norms_clus)).amax().item())
                v_max_indep = max(v_max_indep, v_clus_max)
            # Verify cached v_max_t is finite and NOT under-reported below true v_max_indep!
            if not bool(torch.isfinite(self.v_max_t).item()) or float(self.v_max_t.item()) < v_max_indep:
                return False, float("inf")

            y_dense64 = _indep_dense_attn_fp64(q64, base_k64, base_v64, kc, vc, mk)
            err_t = _indep_l2_norm_upper_fp64(y_dense64 - y_sparse.to(torch.float64))
            if not bool(torch.isfinite(err_t).all().item()):
                return False, float("inf")
            err = float(err_t.max().item())
            bnd = _indep_cert_error_bound_fp64(v_max_indep, self.total_tokens, self.dk, self.dv, delta, orig_dtype)
            if not (math.isfinite(err) and math.isfinite(bnd) and bnd >= 0.0):
                return False, float("inf")
            ratio = (err / bnd) if bnd > 0.0 else (0.0 if err == 0.0 else float("inf"))
            return (err <= bnd), ratio


# ---------------------------------------------------------------------------
# 2. Stage-2 Architecture: FC-Net v2 (+ fc_static_deep & fc_v2_no_comp)
# ---------------------------------------------------------------------------


@dataclass
class FCNetV2Config:
    vocab_size: int = 256
    d_model: int = 128
    n_layers: int = 4
    conv_kernel: int = 4
    hd_heads: int = 4
    hd_head_dim: int = 16
    attn_layers: tuple[int, ...] = (1, 3)
    attn_heads: int = 4
    attn_head_dim: int = 32
    init_log_temp: float = 2.5       # exp(2.5) * sqrt(32) = 68.91 >> 15.23 nats!
    ent_reg_coef: float = 0.005      # strictly causal attention entropy sharpening
    mlp_hidden: int = 408
    use_compiler: bool = True
    frame_size: int = 4              # rigid stride C=4 (+3 EIM-1 B2_L4 slack!)
    n_views: int = 4                 # R=4 -> R/C = 1.0 exact compute parity!
    n_local_views: int = 2           # lags [0, 2]
    compiler_hidden: int = 331
    n_clusters: int = 128
    prune_auto_gate: float = 0.50


class HouseholderDeltaLayer(nn.Module):
    """Fast-clock persistent state tracker with beta = 2*sigmoid in (0, 2)."""

    def __init__(self, d_model: int, n_heads: int = 4, head_dim: int = 16):
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = head_dim
        self.sd = n_heads * head_dim
        self.in_qkv = nn.Linear(d_model, 3 * self.sd, bias=False)
        self.in_ba = nn.Linear(d_model, 2 * n_heads, bias=False)
        self.dt_bias = nn.Parameter(torch.full((n_heads,), -2.5))
        self.A_log = nn.Parameter(torch.zeros(n_heads))
        self.norm = RMSNorm(head_dim)
        self.out_proj = nn.Linear(self.sd, d_model, bias=False)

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
        y, state = chunk_gated_delta_rule(
            q, k, v, g=g, beta=beta, chunk_size=32, initial_state=initial_state, output_final_state=return_state
        )
        out = self.out_proj(self.norm(y).reshape(B, T, self.sd))
        return (out, state) if return_state else out

    def step(self, x_t: torch.Tensor, state: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        B = x_t.shape[0]
        q, k, v = self.in_qkv(x_t).chunk(3, dim=-1)
        q = q.view(B, self.n_heads, self.head_dim)
        k = k.view(B, self.n_heads, self.head_dim)
        v = v.view(B, self.n_heads, self.head_dim)
        b_raw, a_raw = self.in_ba(x_t).chunk(2, dim=-1)
        work_dtype = torch.float64 if x_t.dtype == torch.float64 else torch.float32
        with torch.amp.autocast(device_type=x_t.device.type, enabled=False):
            beta = 2.0 * torch.sigmoid(b_raw.to(work_dtype))
            g = -self.A_log.to(work_dtype).exp() * F.softplus(a_raw.to(work_dtype) + self.dt_bias.to(work_dtype))
        y, state = step_gated_delta_rule(q, k, v, g, beta, state)
        return self.out_proj(self.norm(y).reshape(B, self.sd)), state


class MultiHeadNoPEAttention(nn.Module):
    """Multi-Head NoPE QK-Norm Attention with learned sharp temperature (init log_temp=+2.5) + causal entropy reg."""

    def __init__(self, d_model: int, n_heads: int = 4, head_dim: int = 32, init_log_temp: float = 2.5):
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = head_dim
        self.q_proj = nn.Linear(d_model, n_heads * head_dim, bias=False)
        self.kv_proj = nn.Linear(d_model, 2 * n_heads * head_dim, bias=False)
        self.o_proj = nn.Linear(n_heads * head_dim, d_model, bias=False)
        self.q_norm = RMSNorm(head_dim)
        self.k_norm = RMSNorm(head_dim)
        self.log_temp = nn.Parameter(torch.full((n_heads,), float(init_log_temp)))
        self.null_k = nn.Parameter(torch.randn(n_heads, head_dim) * 0.02)
        self.null_v = nn.Parameter(torch.zeros(n_heads, head_dim))

    def _temp_scale(self, dtype: torch.dtype) -> torch.Tensor:
        return (self.log_temp.clamp(-2.0, 3.5).exp() * (self.head_dim ** -0.5)).to(dtype)

    def project_qkv(self, x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        B, T, _ = x.shape
        q = self.q_norm(self.q_proj(x).view(B, T, self.n_heads, self.head_dim)).transpose(1, 2)
        k, v = self.kv_proj(x).chunk(2, dim=-1)
        k = self.k_norm(k.view(B, T, self.n_heads, self.head_dim)).transpose(1, 2)
        v = v.view(B, T, self.n_heads, self.head_dim).transpose(1, 2)
        scale = self._temp_scale(q.dtype).view(1, self.n_heads, 1, 1)
        return q * scale, k, v

    def forward(
        self,
        x: torch.Tensor,
        compute_entropy: bool = False,
        return_kv: bool = False,
        return_ent_rows: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor, tuple[torch.Tensor, torch.Tensor] | None, torch.Tensor | None]:
        B, T, _ = x.shape
        q, k, v = self.project_qkv(x)
        nk = self.null_k.to(k.dtype).view(1, self.n_heads, 1, self.head_dim).expand(B, -1, 1, -1)
        nv = self.null_v.to(v.dtype).view(1, self.n_heads, 1, self.head_dim).expand(B, -1, 1, -1)
        k_all = torch.cat((nk, k), dim=2)
        v_all = torch.cat((nv, v), dim=2)

        mask = torch.ones(T, T + 1, dtype=torch.bool, device=x.device).tril(1)
        ent_loss = x.new_zeros(())
        ent_rows: torch.Tensor | None = None
        if compute_entropy or return_ent_rows or x.dtype == torch.float64:
            work_dtype = torch.float64 if x.dtype == torch.float64 else torch.float32
            with torch.amp.autocast(device_type=x.device.type, enabled=False):
                sc = (q.to(work_dtype) @ k_all.to(work_dtype).transpose(-1, -2)).masked_fill(~mask, float("-inf"))
                log_p = F.log_softmax(sc, dim=-1)
                p = log_p.exp()
                if compute_entropy or return_ent_rows:
                    per_tok_ent = -(p * log_p.masked_fill(p == 0.0, 0.0)).sum(dim=-1)  # (B, H, T)
                    ent_loss = per_tok_ent.mean().to(x.dtype)
                    if return_ent_rows:
                        ent_rows = per_tok_ent
                attn = (p @ v_all.to(work_dtype)).to(x.dtype)
        else:
            attn = F.scaled_dot_product_attention(q, k_all, v_all, attn_mask=mask, scale=1.0)

        out = self.o_proj(attn.transpose(1, 2).reshape(B, T, self.n_heads * self.head_dim))
        return out, ent_loss, ((k_all, v_all) if return_kv else None), ent_rows


class SwiGLU(nn.Module):
    def __init__(self, d_model: int, hidden: int):
        super().__init__()
        self.gate_up = nn.Linear(d_model, 2 * hidden, bias=False)
        self.down = nn.Linear(hidden, d_model, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        g, u = self.gate_up(x).chunk(2, dim=-1)
        return self.down(F.silu(g) * u)


class FCNetV2Block(nn.Module):
    """One depth block: Conv4 + Householder-Delta (beta in (0,2)) + optional MH-NoPE + optional SwiGLU."""

    def __init__(self, cfg: FCNetV2Config, has_attn: bool, has_mlp: bool):
        super().__init__()
        D = cfg.d_model
        self.has_attn = has_attn
        self.has_mlp = has_mlp
        self.conv_kernel = cfg.conv_kernel
        self.conv = nn.Conv1d(D, D, kernel_size=cfg.conv_kernel, groups=D, bias=False)
        self.conv_norm = RMSNorm(D)
        self.hd = HouseholderDeltaLayer(D, n_heads=cfg.hd_heads, head_dim=cfg.hd_head_dim)
        self.hd_norm = RMSNorm(D)
        self.attn = (
            MultiHeadNoPEAttention(D, cfg.attn_heads, cfg.attn_head_dim, cfg.init_log_temp)
            if has_attn
            else None
        )
        self.attn_norm = RMSNorm(D) if has_attn else None
        self.mlp = SwiGLU(D, cfg.mlp_hidden) if has_mlp else None
        self.mlp_norm = RMSNorm(D) if has_mlp else None

    def forward(
        self,
        x: torch.Tensor,
        compute_entropy: bool = False,
        return_kv: bool = False,
        return_hd_state: bool = False,
        return_ent_rows: bool = False,
    ):
        B, T, D = x.shape
        x_pad = F.pad(x.transpose(1, 2), (self.conv_kernel - 1, 0))
        x_conv = F.conv1d(x_pad, self.conv.weight.to(x.dtype), groups=D).transpose(1, 2)
        h = self.conv_norm(x + x_conv)
        if return_hd_state:
            hd_out, hd_st = self.hd(h, return_state=True)
        else:
            hd_out, hd_st = self.hd(h), None
        h = self.hd_norm(h + hd_out.to(h.dtype))

        ent = x.new_zeros(())
        kv = None
        ent_rows = None
        if self.attn is not None and self.attn_norm is not None:
            a_out, ent, kv, ent_rows = self.attn(
                h, compute_entropy=compute_entropy, return_kv=return_kv, return_ent_rows=return_ent_rows
            )
            h = self.attn_norm(h + a_out.to(h.dtype))

        if self.mlp is not None and self.mlp_norm is not None:
            h = self.mlp_norm(h + self.mlp(h).to(h.dtype))
        return h, ent, kv, hd_st, ent_rows


class RigidStrideFrameCompiler(nn.Module):
    """Compute-parity R/C=1.0, K=1 Rigid-Stride Dynamic Frame Compiler (R=4, C=4 -> ZERO FLOP starvation!)."""

    def __init__(self, cfg: FCNetV2Config):
        super().__init__()
        D = cfg.d_model
        R = cfg.n_views
        R_loc = cfg.n_local_views
        R_ret = R - R_loc
        require(R_loc == 2 and R_ret == 2 and cfg.frame_size == 4, "Expected R=4 (2 local + 2 ret), C=4")
        self.cfg = cfg
        self.r_loc = R_loc
        self.r_ret = R_ret
        self.dk = cfg.attn_head_dim
        self.register_buffer("local_lags", torch.tensor([0, 2], dtype=torch.long), persistent=False)

        self.q_slow_proj = nn.Linear(D, R_ret * self.dk, bias=False)
        self.qs_norm = RMSNorm(self.dk)
        self.slow_log_temp = nn.Parameter(torch.full((R_ret,), float(cfg.init_log_temp)))
        self.slow_mem_out = nn.Linear(self.dk, D, bias=False)
        self.P = nn.Parameter(torch.randn(R, D) * 0.15)
        self.U = nn.Parameter(torch.randn(D, cfg.compiler_hidden) / math.sqrt(1.5 * D))
        self.V = nn.Parameter(torch.randn(cfg.compiler_hidden, 2 * D) / math.sqrt(cfg.compiler_hidden))
        self.dyn_out = nn.Linear(D, D, bias=False)
        self.dyn_norm = RMSNorm(D)

    def _slow_temp_scale(self, dtype: torch.dtype) -> torch.Tensor:
        return (self.slow_log_temp.clamp(-2.0, 3.5).exp() * (self.dk ** -0.5)).to(dtype)

    def compile_views(self, views: torch.Tensor, f_b: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        f_exp = f_b.unsqueeze(-2)
        p_cast = self.P.to(views.dtype)
        x_in = views * (1.0 + 0.5 * f_exp) + 0.5 * f_exp + p_cast
        z_both = torch.tanh(F.silu(x_in @ self.U.to(views.dtype)) @ self.V.to(views.dtype))
        return z_both.chunk(2, dim=-1)

    def apply_compiled(self, h: torch.Tensor, z_k: torch.Tensor, z_v: torch.Tensor) -> torch.Tensor:
        gates = F.silu((z_k.to(h.dtype) @ h.unsqueeze(-1)).squeeze(-1) / math.sqrt(self.cfg.d_model))
        delta = (gates.unsqueeze(-2) @ z_v.to(h.dtype)).squeeze(-2)
        return self.dyn_norm(h + self.dyn_out(delta).to(h.dtype))

    def forward_parallel(
        self,
        f: torch.Tensor,
        k_all: torch.Tensor,
        v_all: torch.Tensor,
    ) -> tuple[torch.Tensor, list[int]]:
        B, T, D = f.shape
        C = self.cfg.frame_size
        n_rel = T // C
        if n_rel == 0:
            z0 = f.new_zeros(B, T, self.cfg.n_views, D)
            return self.apply_compiled(f, z0, z0), []

        rel_idx = torch.arange(C - 1, n_rel * C, C, device=f.device)
        f_rel = f[:, rel_idx, :]
        loc_idx = rel_idx.unsqueeze(-1) - self.local_lags.unsqueeze(0)
        loc_views = f[:, loc_idx, :]

        t_slow = self._slow_temp_scale(k_all.dtype).view(1, self.r_ret, 1, 1)
        qs = self.qs_norm(self.q_slow_proj(f_rel).view(B, n_rel, self.r_ret, self.dk)).transpose(1, 2).to(k_all.dtype) * t_slow
        k_sub = k_all[:, : self.r_ret, :, :]
        v_sub = v_all[:, : self.r_ret, :, :]
        col_pos = torch.arange(T + 1, device=f.device).unsqueeze(0)
        mask_slow = col_pos <= (rel_idx.unsqueeze(1) + 1)
        if f.dtype == torch.float64:
            sc = (qs @ k_sub.transpose(-1, -2)).masked_fill(~mask_slow, float("-inf"))
            ret_v = F.softmax(sc, dim=-1) @ v_sub
        else:
            ret_v = F.scaled_dot_product_attention(qs, k_sub, v_sub, attn_mask=mask_slow, scale=1.0)
        ret_views = self.slow_mem_out(ret_v.transpose(1, 2)).to(f.dtype)

        views = torch.cat((loc_views, ret_views), dim=2)
        zk_rel, zv_rel = self.compile_views(views, f_rel)

        z_k_tab = torch.cat((zk_rel.new_zeros(B, 1, self.cfg.n_views, D), zk_rel), dim=1)
        z_v_tab = torch.cat((zv_rel.new_zeros(B, 1, self.cfg.n_views, D), zv_rel), dim=1)
        tok_pos = torch.arange(T, device=f.device)
        frame_slot = ((tok_pos + 1) // C).clamp_max(n_rel)
        zk_tok = z_k_tab[:, frame_slot, :, :]
        zv_tok = z_v_tab[:, frame_slot, :, :]
        return self.apply_compiled(f, zk_tok, zv_tok), rel_idx.tolist()


class FCNetV2(nn.Module):
    """FC-Net v2 (and exact matched ablations fc_static_deep & fc_v2_no_comp)."""

    def __init__(self, cfg: FCNetV2Config):
        super().__init__()
        self.cfg = cfg
        D = cfg.d_model
        self.embed = nn.Embedding(cfg.vocab_size, D)
        attn_set = set(cfg.attn_layers)
        self.blocks = nn.ModuleList(
            [
                FCNetV2Block(
                    cfg,
                    has_attn=(i in attn_set),
                    has_mlp=(not (cfg.use_compiler and i == cfg.n_layers - 1)),
                )
                for i in range(cfg.n_layers)
            ]
        )
        self.compiler = RigidStrideFrameCompiler(cfg) if cfg.use_compiler else None
        self.final_norm = RMSNorm(D)
        self.lm_head = nn.Linear(D, cfg.vocab_size, bias=False)
        self._init_weights()

    def _init_weights(self) -> None:
        nn.init.normal_(self.embed.weight, std=0.02)
        nn.init.normal_(self.lm_head.weight, std=1.0 / math.sqrt(self.cfg.d_model))
        resid_scale = 1.0 / math.sqrt(2.0 * self.cfg.n_layers)
        for blk in self.blocks:
            nn.init.normal_(blk.conv.weight, std=0.02)
            for m in (blk.hd.in_qkv, blk.hd.in_ba):
                nn.init.normal_(m.weight, std=1.0 / math.sqrt(m.in_features))
            nn.init.normal_(blk.hd.out_proj.weight, std=resid_scale / math.sqrt(blk.hd.out_proj.in_features))
            if blk.attn is not None:
                nn.init.normal_(blk.attn.q_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.attn.kv_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.attn.o_proj.weight, std=resid_scale / math.sqrt(blk.attn.o_proj.in_features))
            if blk.mlp is not None:
                nn.init.normal_(blk.mlp.gate_up.weight, std=1.0 / math.sqrt(self.cfg.d_model))
                nn.init.normal_(blk.mlp.down.weight, std=resid_scale / math.sqrt(blk.mlp.down.in_features))
        if self.compiler is not None:
            nn.init.normal_(self.compiler.q_slow_proj.weight, std=1.0 / math.sqrt(self.cfg.d_model))
            nn.init.normal_(self.compiler.slow_mem_out.weight, std=1.0 / math.sqrt(self.compiler.dk))
            nn.init.normal_(self.compiler.dyn_out.weight, std=resid_scale / math.sqrt(self.cfg.d_model))

    def forward(
        self,
        input_ids: torch.Tensor,
        targets: torch.Tensor | None = None,
        return_trace: bool = False,
        return_ent_rows: bool = False,
    ):
        x = self.embed(input_ids)
        compute_ent = (targets is not None) and (self.cfg.ent_reg_coef > 0.0)
        ent_total = x.new_zeros(())
        ent_rows_list: list[torch.Tensor] = []
        last_kv: tuple[torch.Tensor, torch.Tensor] | None = None
        for i, blk in enumerate(self.blocks):
            need_kv = self.compiler is not None and i == self.cfg.n_layers - 1
            x, ent_i, kv_i, _, er_i = blk(
                x, compute_entropy=compute_ent, return_kv=need_kv, return_ent_rows=return_ent_rows
            )
            ent_total = ent_total + ent_i
            if er_i is not None:
                ent_rows_list.append(er_i)
            if need_kv:
                last_kv = kv_i

        rel_positions: list[int] = []
        if self.compiler is not None:
            require(last_kv is not None, "Expected last-layer KV for compiler")
            k_all, v_all = last_kv
            x, rel_positions = self.compiler.forward_parallel(x, k_all, v_all)

        logits = self.lm_head(self.final_norm(x))
        n_attn = max(1, len(self.cfg.attn_layers))
        aux = (self.cfg.ent_reg_coef / n_attn) * ent_total if compute_ent else logits.new_zeros(())
        if return_trace or return_ent_rows:
            return logits, aux, {"release_positions": rel_positions, "ent_rows": ent_rows_list}
        return logits, aux


class FCNetV2Stream:
    """Exact streaming decoder for FCNetV2 with ClusteredCertifiedArchive (B1-B4, B7, B12 hardened!)."""

    def __init__(self, model: FCNetV2, certified_delta: float = 0.0, chronological_blocks: bool = False):
        self.m = model
        self.cfg = model.cfg
        self.certified_delta = certified_delta
        self.chronological_blocks = chronological_blocks
        self.device = model.embed.weight.device
        self.dtype = model.embed.weight.dtype
        D = self.cfg.d_model
        work_dt = torch.float64 if self.dtype == torch.float64 else torch.float32

        self.conv_bufs = [torch.zeros(self.cfg.conv_kernel, D, dtype=self.dtype, device=self.device) for _ in range(self.cfg.n_layers)]
        self.hd_states = [
            torch.zeros(1, self.cfg.hd_heads, self.cfg.hd_head_dim, self.cfg.hd_head_dim, dtype=work_dt, device=self.device)
            for _ in range(self.cfg.n_layers)
        ]
        self.archives: dict[int, ClusteredCertifiedArchive] = {}
        for i, blk in enumerate(model.blocks):
            if blk.attn is not None:
                self.archives[i] = ClusteredCertifiedArchive(
                    blk.attn.null_k,
                    blk.attn.null_v,
                    n_clusters=self.cfg.n_clusters,
                )
        self.f_ring = torch.zeros(3, D, dtype=self.dtype, device=self.device)
        self.z_k = torch.zeros(self.cfg.n_views, D, dtype=self.dtype, device=self.device)
        self.z_v = torch.zeros(self.cfg.n_views, D, dtype=self.dtype, device=self.device)
        # R2-7 + R3-1 Fix: Pre-allocate reusable device constants & expose per-step on-device selection evidence!
        self._true_t = torch.tensor(True, dtype=torch.bool, device=self.device)
        self._zero_f64_t = torch.tensor(0.0, dtype=torch.float64, device=self.device)
        self._comp_head_indices: tuple[int, ...] = tuple(range(model.compiler.r_ret)) if model.compiler is not None else ()
        if model.compiler is not None and (self.cfg.n_layers - 1) in self.archives:
            self.archives[self.cfg.n_layers - 1]._resolve_head_idx(self._comp_head_indices)
        self.t = 0
        self.release_positions: list[int] = []
        self.last_pruned_tokens = 0
        self.last_total_causal_tokens = 0
        self.last_pruned_clusters = 0
        self.last_total_clusters = 0
        self.last_step_cert_ok = True
        self.last_step_cert_ok_t = self._true_t
        self.last_step_pruned_tokens_t = self._zero_f64_t
        self.last_step_kept_masks: list[torch.Tensor | None] = []
        self.last_step_pruned_per_query_t: list[torch.Tensor] = []
        self.last_step_query_meta: list[tuple[int, tuple[int, ...] | None]] = []
        self.last_step_cert_queries = 0
        self.last_step_cert_violations = 0
        self.last_step_cert_max_ratio = 0.0

    def clone(self, certified_delta: float | None = None) -> "FCNetV2Stream":
        dup = FCNetV2Stream(
            self.m,
            certified_delta=(self.certified_delta if certified_delta is None else certified_delta),
            chronological_blocks=self.chronological_blocks,
        )
        dup.conv_bufs = [b.clone() for b in self.conv_bufs]
        dup.hd_states = [s.clone() for s in self.hd_states]
        dup.archives = {i: a.clone() for i, a in self.archives.items()}
        dup.f_ring = self.f_ring.clone()
        dup.z_k = self.z_k.clone()
        dup.z_v = self.z_v.clone()
        dup.t = self.t
        dup.release_positions = list(self.release_positions)
        return dup

    @torch.no_grad()
    def prefill(self, tokens: list[int]) -> torch.Tensor:
        T = len(tokens)
        require(T > 0, "prefill requires non-empty tokens")
        m = self.m
        cfg = self.cfg
        inp = torch.tensor([tokens], dtype=torch.long, device=self.device)
        x = m.embed(inp)
        last_kv: tuple[torch.Tensor, torch.Tensor] | None = None

        for i, blk in enumerate(m.blocks):
            self.conv_bufs[i].zero_()
            n_c = min(cfg.conv_kernel, T)
            self.conv_bufs[i][-n_c:] = x[0, T - n_c :]
            need_kv = blk.attn is not None
            x, _, kv_i, hd_st, _ = blk(x, compute_entropy=False, return_kv=need_kv, return_hd_state=True)
            require(hd_st is not None, "Expected HD state during prefill")
            self.hd_states[i] = hd_st
            if need_kv and kv_i is not None:
                k_all, v_all = kv_i
                self.archives[i].build_prefill_clusters(
                    k_all[0, :, 1:, :],
                    v_all[0, :, 1:, :],
                    chronological=self.chronological_blocks,
                )
                if i == cfg.n_layers - 1:
                    last_kv = kv_i

        self.f_ring.zero_()
        n_f = min(3, T)
        for lag in range(n_f):
            self.f_ring[lag] = x[0, T - 1 - lag]

        if m.compiler is not None:
            require(last_kv is not None, "Expected last KV for compiler prefill")
            k_all, v_all = last_kv
            C = cfg.frame_size
            n_rel = T // C
            rel_idx = [C * (j + 1) - 1 for j in range(n_rel)]
            self.release_positions = list(rel_idx)
            if n_rel > 0:
                last_b = rel_idx[-1]
                loc_views = torch.stack([x[0, last_b], x[0, last_b - 2]], dim=0)
                f_b = x[0, last_b]
                t_slow = m.compiler._slow_temp_scale(k_all.dtype).view(m.compiler.r_ret, 1)
                qs = m.compiler.qs_norm(m.compiler.q_slow_proj(f_b).view(m.compiler.r_ret, m.compiler.dk)).to(k_all.dtype) * t_slow
                k_sub = k_all[0, : m.compiler.r_ret, : last_b + 2, :]
                v_sub = v_all[0, : m.compiler.r_ret, : last_b + 2, :]
                if self.dtype == torch.float64:
                    sc = (qs.unsqueeze(1) @ k_sub.transpose(-1, -2)).squeeze(1)
                    ret_v = (F.softmax(sc, dim=-1).unsqueeze(1) @ v_sub).squeeze(1)
                else:
                    ret_v = F.scaled_dot_product_attention(qs.unsqueeze(1), k_sub, v_sub, scale=1.0).squeeze(1)
                ret_views = m.compiler.slow_mem_out(ret_v).to(x.dtype)
                views = torch.cat((loc_views, ret_views), dim=0)
                self.z_k, self.z_v = m.compiler.compile_views(views, f_b)
            else:
                self.z_k.zero_()
                self.z_v.zero_()
            h_last = m.compiler.apply_compiled(x[0, -1], self.z_k, self.z_v)
        else:
            h_last = x[0, -1]

        self.t = T
        return m.lm_head(m.final_norm(h_last))

    def _step_from_embed(
        self,
        x_t: torch.Tensor,
        verify_local_cert: bool = False,
        sync_telemetry: bool = True,
    ) -> tuple[torch.Tensor, bool]:
        m = self.m
        cfg = self.cfg
        pruned_tok, tot_causal_tok, pruned_c, tot_c = 0, 0, 0, 0
        cert_ok_t = self._true_t
        step_pruned_t = self._zero_f64_t
        step_kept_masks: list[torch.Tensor | None] = []
        step_pruned_per_q: list[torch.Tensor] = []
        step_query_meta: list[tuple[int, tuple[int, ...] | None]] = []
        cert_ok = True
        cert_q = 0
        cert_v = 0
        cert_ratio = 0.0

        for i, blk in enumerate(m.blocks):
            cbuf = torch.cat((self.conv_bufs[i][1:], x_t.unsqueeze(0)), dim=0)
            self.conv_bufs[i] = cbuf
            x_conv = (cbuf * blk.conv.weight.to(x_t.dtype).squeeze(1).T).sum(dim=0)
            h = blk.conv_norm(x_t + x_conv)
            hd_out, self.hd_states[i] = blk.hd.step(h.unsqueeze(0), self.hd_states[i])
            h = blk.hd_norm(h + hd_out.squeeze(0).to(h.dtype))

            if blk.attn is not None and blk.attn_norm is not None:
                q_t, k_t, v_t = blk.attn.project_qkv(h.view(1, 1, -1))
                q_h = q_t[0, :, 0, :]
                k_h = k_t[0, :, 0, :]
                v_h = v_t[0, :, 0, :]
                arch = self.archives[i]
                arch.push_step(k_h, v_h)
                a_v = arch.query(q_h, delta=self.certified_delta, sync_telemetry=sync_telemetry)
                cert_ok_t = cert_ok_t & arch.last_cert_ok_t
                step_pruned_t = step_pruned_t + arch.last_pruned_tokens_t
                step_kept_masks.append(arch.last_kept_cluster_mask)
                step_pruned_per_q.append(arch.last_pruned_tokens_t)
                step_query_meta.append((i, None))
                tot_causal_tok += arch.last_total_causal_tokens
                if sync_telemetry:
                    pruned_tok += arch.last_pruned_tokens
                    pruned_c += arch.last_pruned_clusters
                    tot_c += arch.last_total_clusters
                    if not arch.last_cert_ok:
                        cert_ok = False
                if verify_local_cert and self.certified_delta > 0.0:
                    ok_q, rat_q = arch.verify_query_certificate(q_h, a_v, self.certified_delta)
                    cert_q += 1
                    if not ok_q:
                        cert_ok = False
                        cert_v += 1
                    cert_ratio = max(cert_ratio, rat_q) if (math.isfinite(cert_ratio) and math.isfinite(rat_q)) else float("inf")
                a_out = blk.attn.o_proj(a_v.reshape(-1).to(h.dtype))
                h = blk.attn_norm(h + a_out)

            if blk.mlp is not None and blk.mlp_norm is not None:
                h = blk.mlp_norm(h + blk.mlp(h).to(h.dtype))
            x_t = h

        self.f_ring = torch.cat((x_t.unsqueeze(0), self.f_ring[:-1]), dim=0)
        fired = False
        if m.compiler is not None:
            if (self.t % cfg.frame_size) == (cfg.frame_size - 1):
                fired = True
                self.release_positions.append(self.t)
                loc_views = self.f_ring[m.compiler.local_lags]
                t_slow = m.compiler._slow_temp_scale(x_t.dtype).view(m.compiler.r_ret, 1)
                qs = m.compiler.qs_norm(m.compiler.q_slow_proj(x_t).view(m.compiler.r_ret, m.compiler.dk)).to(x_t.dtype) * t_slow
                arch_last = self.archives[cfg.n_layers - 1]
                ret_v = arch_last.query(qs, delta=self.certified_delta, head_indices=self._comp_head_indices, sync_telemetry=sync_telemetry)
                cert_ok_t = cert_ok_t & arch_last.last_cert_ok_t
                step_pruned_t = step_pruned_t + arch_last.last_pruned_tokens_t
                step_kept_masks.append(arch_last.last_kept_cluster_mask)
                step_pruned_per_q.append(arch_last.last_pruned_tokens_t)
                step_query_meta.append((cfg.n_layers - 1, self._comp_head_indices))
                tot_causal_tok += arch_last.last_total_causal_tokens
                if sync_telemetry:
                    pruned_tok += arch_last.last_pruned_tokens
                    pruned_c += arch_last.last_pruned_clusters
                    tot_c += arch_last.last_total_clusters
                    if not arch_last.last_cert_ok:
                        cert_ok = False
                if verify_local_cert and self.certified_delta > 0.0:
                    ok_c, rat_c = arch_last.verify_query_certificate(qs, ret_v, self.certified_delta, head_indices=self._comp_head_indices)
                    cert_q += 1
                    if not ok_c:
                        cert_ok = False
                        cert_v += 1
                    cert_ratio = max(cert_ratio, rat_c) if (math.isfinite(cert_ratio) and math.isfinite(rat_c)) else float("inf")
                ret_views = m.compiler.slow_mem_out(ret_v).to(x_t.dtype)
                views = torch.cat((loc_views, ret_views), dim=0)
                self.z_k, self.z_v = m.compiler.compile_views(views, x_t)
            x_t = m.compiler.apply_compiled(x_t, self.z_k, self.z_v)

        self.last_step_cert_ok_t = cert_ok_t
        self.last_step_pruned_tokens_t = step_pruned_t
        self.last_step_kept_masks = step_kept_masks
        self.last_step_pruned_per_query_t = step_pruned_per_q
        self.last_step_query_meta = step_query_meta
        self.last_total_causal_tokens = tot_causal_tok
        if sync_telemetry:
            self.last_pruned_tokens = pruned_tok
            self.last_pruned_clusters = pruned_c
            self.last_total_clusters = tot_c
            self.last_step_cert_ok = cert_ok
            self.last_step_cert_queries = cert_q
            self.last_step_cert_violations = cert_v
            self.last_step_cert_max_ratio = cert_ratio
        logits = m.lm_head(m.final_norm(x_t))
        self.t += 1
        return logits, fired

    def step(self, token_id: int, verify_local_cert: bool = False, sync_telemetry: bool = True) -> tuple[torch.Tensor, bool]:
        return self._step_from_embed(self.m.embed.weight[token_id], verify_local_cert=verify_local_cert, sync_telemetry=sync_telemetry)

    def step_tensor(
        self,
        tok_1: torch.Tensor,
        verify_local_cert: bool = False,
        sync_telemetry: bool = False,
    ) -> tuple[torch.Tensor, bool]:
        """B12 + R2-7 Fix: Zero-host-sync tensor step matching Static*Decoders (0 .item(), 0 nonzero!)."""
        return self._step_from_embed(
            self.m.embed(tok_1)[0],
            verify_local_cert=verify_local_cert,
            sync_telemetry=(sync_telemetry or verify_local_cert),
        )


# ---------------------------------------------------------------------------
# 3. Matched Baselines: LlamaRoPE (5L, 962,944) & Qwen4Mini (4L, 962,944, B6 Fixed!)
# ---------------------------------------------------------------------------


@dataclass
class LlamaConfig:
    vocab_size: int = 256
    d_model: int = 128
    n_layers: int = 5
    n_heads: int = 4
    mlp_hidden: int = 296
    rope_base: float = 10000.0


class LlamaBlock(nn.Module):
    def __init__(self, cfg: LlamaConfig):
        super().__init__()
        D = cfg.d_model
        self.n_heads = cfg.n_heads
        self.hd = D // cfg.n_heads
        self.norm1 = RMSNorm(D)
        self.qkv = nn.Linear(D, 3 * D, bias=False)
        self.o_proj = nn.Linear(D, D, bias=False)
        self.norm2 = RMSNorm(D)
        self.gate_up = nn.Linear(D, 2 * cfg.mlp_hidden, bias=False)
        self.down = nn.Linear(cfg.mlp_hidden, D, bias=False)

    def forward(self, x: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor, kv_cache: list | None = None) -> torch.Tensor:
        B, T, D = x.shape
        h = self.norm1(x)
        q, k, v = self.qkv(h).chunk(3, dim=-1)
        q = q.view(B, T, self.n_heads, self.hd).transpose(1, 2)
        k = k.view(B, T, self.n_heads, self.hd).transpose(1, 2)
        v = v.view(B, T, self.n_heads, self.hd).transpose(1, 2)
        q, k = apply_rope(q, k, cos, sin)
        if kv_cache is not None:
            if kv_cache[0] is not None:
                k = torch.cat((kv_cache[0], k), dim=2)
                v = torch.cat((kv_cache[1], v), dim=2)
            kv_cache[0], kv_cache[1] = k, v
        S = k.shape[2]
        if x.dtype == torch.float64:
            sc = (q @ k.transpose(-1, -2)) * (self.hd ** -0.5)
            if T > 1:
                cmask = torch.ones(T, S, dtype=torch.bool, device=x.device).tril(S - T)
                sc = sc.masked_fill(~cmask, float("-inf"))
            attn = F.softmax(sc, dim=-1) @ v
        else:
            if T == 1:
                attn = F.scaled_dot_product_attention(q, k, v, is_causal=False)
            elif S == T:
                attn = F.scaled_dot_product_attention(q, k, v, is_causal=True)
            else:
                cmask = torch.ones(T, S, dtype=torch.bool, device=x.device).tril(S - T)
                attn = F.scaled_dot_product_attention(q, k, v, attn_mask=cmask)
        x = x + self.o_proj(attn.transpose(1, 2).reshape(B, T, D))
        gate, up = self.gate_up(self.norm2(x)).chunk(2, dim=-1)
        return x + self.down(F.silu(gate) * up)


class LlamaRoPE(nn.Module):
    def __init__(self, cfg: LlamaConfig):
        super().__init__()
        self.cfg = cfg
        self.embed = nn.Embedding(cfg.vocab_size, cfg.d_model)
        self.layers = nn.ModuleList([LlamaBlock(cfg) for _ in range(cfg.n_layers)])
        self.final_norm = RMSNorm(cfg.d_model)
        self.lm_head = nn.Linear(cfg.d_model, cfg.vocab_size, bias=False)
        self._init_weights()

    def _init_weights(self) -> None:
        nn.init.normal_(self.embed.weight, std=0.02)
        nn.init.normal_(self.lm_head.weight, std=1.0 / math.sqrt(self.cfg.d_model))
        resid_scale = 1.0 / math.sqrt(2.0 * self.cfg.n_layers)
        for blk in self.layers:
            nn.init.normal_(blk.qkv.weight, std=1.0 / math.sqrt(self.cfg.d_model))
            nn.init.normal_(blk.o_proj.weight, std=resid_scale / math.sqrt(self.cfg.d_model))
            nn.init.normal_(blk.gate_up.weight, std=1.0 / math.sqrt(self.cfg.d_model))
            nn.init.normal_(blk.down.weight, std=resid_scale / math.sqrt(self.cfg.mlp_hidden))

    def forward(self, input_ids: torch.Tensor, targets: torch.Tensor | None = None, kv_caches: list | None = None, offset: int = 0):
        B, T = input_ids.shape
        x = self.embed(input_ids)
        hd = self.cfg.d_model // self.cfg.n_heads
        cos, sin = build_rope_cache(T, hd, self.cfg.rope_base, x.device, x.dtype, offset=offset)
        for i, blk in enumerate(self.layers):
            c = kv_caches[i] if kv_caches is not None else None
            x = blk(x, cos, sin, kv_cache=c)
        return self.lm_head(self.final_norm(x)), x.new_zeros(())


class LlamaStream:
    def __init__(self, model: LlamaRoPE):
        self.m = model
        self.caches = [[None, None] for _ in range(model.cfg.n_layers)]
        self.t = 0

    def clone(self) -> "LlamaStream":
        dup = LlamaStream(self.m)
        dup.t = self.t
        dup.caches = [[None if c[0] is None else c[0].clone(), None if c[1] is None else c[1].clone()] for c in self.caches]
        return dup

    def step(self, token_id: int) -> torch.Tensor:
        inp = torch.tensor([[token_id]], dtype=torch.long, device=self.m.embed.weight.device)
        logits, _ = self.m(inp, kv_caches=self.caches, offset=self.t)
        self.t += 1
        return logits[0, 0]

    def step_tensor(self, tok_1: torch.Tensor) -> torch.Tensor:
        logits, _ = self.m(tok_1.view(1, 1), kv_caches=self.caches, offset=self.t)
        self.t += 1
        return logits[0, 0]


@dataclass
class Qwen4MiniConfig:
    vocab_size: int = 256
    d_model: int = 128
    n_layers: int = 4
    hc_count: int = 4
    hc_lowrank: int = 16
    gdn_k_heads: int = 4
    gdn_v_heads: int = 8
    gdn_head_dim: int = 16
    gdn_conv_kernel: int = 4
    attn_q_heads: int = 4
    attn_kv_heads: int = 1
    attn_head_dim: int = 32
    partial_rotary_dim: int = 8
    idx_q_heads: int = 2
    idx_head_dim: int = 48
    idx_group_size: int = 4
    idx_budget: int = 64
    num_experts: int = 8
    top_k: int = 2
    moe_ff: int = 32
    shared_ff: int = 32
    rope_base: float = 10000.0
    router_aux_coef: float = 0.001


class Qwen4MiniGatedResidual(nn.Module):
    def __init__(self, d_model: int, hc_count: int = 4, hc_lowrank: int = 16, use_combine: bool = True):
        super().__init__()
        self.hc_count = hc_count
        self.d_model = d_model
        hc_d = hc_count * d_model
        self.hc_norm = RMSNorm(hc_d, group_size=d_model, zero_centered=True)
        self.down = nn.Linear(hc_d, hc_lowrank, bias=False)
        self.up = nn.Linear(hc_lowrank, hc_d, bias=False)
        self.inject = nn.Linear(hc_d, hc_count, bias=False) if use_combine else None

    def forward(self, h: torch.Tensor):
        hn = self.hc_norm(h)
        w = torch.sigmoid(self.up(F.silu(self.down(hn) / self.hc_count)))
        mixed = (w.unflatten(-1, (self.hc_count, self.d_model)) * hn.unflatten(-1, (self.hc_count, self.d_model))).mean(dim=-2)
        if self.inject is None:
            return mixed
        inj = 2.0 * torch.sigmoid(self.inject(hn) / self.hc_count)
        return mixed, h, inj


class Qwen4MiniGDN(nn.Module):
    def __init__(self, cfg: Qwen4MiniConfig):
        super().__init__()
        D = cfg.d_model
        self.nk, self.nv, self.hd = cfg.gdn_k_heads, cfg.gdn_v_heads, cfg.gdn_head_dim
        self.kdim, self.vdim = self.nk * self.hd, self.nv * self.hd
        self.cdim = 2 * self.kdim + self.vdim
        self.ck = cfg.gdn_conv_kernel
        self.in_qkv = nn.Linear(D, self.cdim, bias=False)
        self.in_z = nn.Linear(D, self.vdim, bias=False)
        self.in_ba = nn.Linear(D, 2 * self.nv, bias=False)
        self.conv = nn.Conv1d(self.cdim, self.cdim, kernel_size=self.ck, groups=self.cdim, bias=False)
        self.dt_bias = nn.Parameter(torch.full((self.nv,), -3.0))
        self.A_log = nn.Parameter(torch.zeros(self.nv))
        self.norm = RMSNormGated(self.hd, activation="sigmoid")
        self.out_proj = nn.Linear(self.vdim, D, bias=False)

    def forward(self, x: torch.Tensor, state: dict | None = None) -> torch.Tensor:
        B, T, _ = x.shape
        qkv = self.in_qkv(x).transpose(1, 2)
        w_conv = self.conv.weight.to(qkv.dtype)
        if state is not None:
            cbuf = state.get("conv")
            if cbuf is None:
                cbuf = qkv.new_zeros(B, self.cdim, self.ck - 1)
            qkv_in = torch.cat((cbuf, qkv), dim=-1)
            state["conv"] = qkv_in[:, :, -(self.ck - 1) :]
            qkv = F.silu(F.conv1d(qkv_in, w_conv, groups=self.cdim))
        else:
            qkv = F.silu(F.conv1d(F.pad(qkv, (self.ck - 1, 0)), w_conv, groups=self.cdim))
        qkv = qkv.transpose(1, 2)
        q, k, v = qkv.split([self.kdim, self.kdim, self.vdim], dim=-1)
        q = q.view(B, T, self.nk, self.hd)
        k = k.view(B, T, self.nk, self.hd)
        v = v.view(B, T, self.nv, self.hd)
        z = self.in_z(x).view(B, T, self.nv, self.hd)
        b_raw, a_raw = self.in_ba(x).chunk(2, dim=-1)
        work_dtype = torch.float64 if x.dtype == torch.float64 else torch.float32
        with torch.amp.autocast(device_type=x.device.type, enabled=False):
            beta = torch.sigmoid(b_raw.to(work_dtype))
            g = -self.A_log.to(work_dtype).exp() * F.softplus(a_raw.to(work_dtype) + self.dt_bias.to(work_dtype))
        if state is not None and T == 1:
            st = state.get("rec")
            if st is None:
                st = torch.zeros(B, self.nv, self.hd, self.hd, dtype=work_dtype, device=x.device)
            y, st = step_gated_delta_rule(q[:, 0], k[:, 0], v[:, 0], g[:, 0], beta[:, 0], st)
            state["rec"] = st
            y = y.unsqueeze(1)
        else:
            init_st = state.get("rec") if state is not None else None
            y, st = chunk_gated_delta_rule(q, k, v, g=g, beta=beta, chunk_size=32, initial_state=init_st, output_final_state=(state is not None))
            if state is not None:
                state["rec"] = st
        return self.out_proj(self.norm(y, z).reshape(B, T, self.vdim))


class Qwen4MiniQSA(nn.Module):
    def __init__(self, cfg: Qwen4MiniConfig):
        super().__init__()
        D = cfg.d_model
        self.nq, self.nkv, self.hd = cfg.attn_q_heads, cfg.attn_kv_heads, cfg.attn_head_dim
        self.rdim = cfg.partial_rotary_dim
        self.inq, self.ihd = cfg.idx_q_heads, cfg.idx_head_dim
        self.gs, self.budget = cfg.idx_group_size, cfg.idx_budget
        self.q_proj = nn.Linear(D, self.nq * self.hd * 2, bias=False)
        self.k_proj = nn.Linear(D, self.nkv * self.hd, bias=False)
        self.v_proj = nn.Linear(D, self.nkv * self.hd, bias=False)
        self.o_proj = nn.Linear(self.nq * self.hd, D, bias=False)
        self.q_norm = RMSNorm(self.hd, zero_centered=True)
        self.k_norm = RMSNorm(self.hd, zero_centered=True)
        self.idx_qk = nn.Linear(D, (self.inq + 1) * self.ihd, bias=False)
        self.idx_qn = RMSNorm(self.ihd, zero_centered=True)
        self.idx_kn = RMSNorm(self.ihd, zero_centered=True)

    def forward(
        self,
        x: torch.Tensor,
        cos: torch.Tensor,
        sin: torch.Tensor,
        state: dict | None = None,
        offset: int = 0,
        input_ids: torch.Tensor | None = None,
        targets: torch.Tensor | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        B, T, _ = x.shape
        q_raw, gate = self.q_proj(x).view(B, T, self.nq, self.hd * 2).chunk(2, dim=-1)
        gate = gate.reshape(B, T, self.nq * self.hd)
        q = self.q_norm(q_raw).transpose(1, 2)
        k = self.k_norm(self.k_proj(x).view(B, T, self.nkv, self.hd)).transpose(1, 2)
        v = self.v_proj(x).view(B, T, self.nkv, self.hd).transpose(1, 2)
        q, k = apply_rope(q, k, cos, sin)

        iq, ik = self.idx_qk(x).split([self.inq * self.ihd, self.ihd], dim=-1)
        iq = self.idx_qn(iq.view(B, T, self.inq, self.ihd)).transpose(1, 2)
        iq, _ = apply_rope(iq, iq[:, :1], cos, sin)

        if state is not None:
            if state.get("k") is not None:
                k = torch.cat((state["k"], k), dim=2)
                v = torch.cat((state["v"], v), dim=2)
                ik_all = torch.cat((state["ik"], ik), dim=1)
                cos_all = torch.cat((state["cos"], cos), dim=1)
                sin_all = torch.cat((state["sin"], sin), dim=1)
            else:
                ik_all, cos_all, sin_all = ik, cos, sin
            state["k"], state["v"], state["ik"], state["cos"], state["sin"] = k, v, ik_all, cos_all, sin_all
        else:
            ik_all, cos_all, sin_all = ik, cos, sin

        S = k.shape[2]
        n_blk = S // self.gs
        work_dtype = torch.float64 if x.dtype == torch.float64 else torch.float32
        q_pos = torch.arange(offset, offset + T, device=x.device)
        complete_blks = (q_pos + 1) // self.gs
        sel_mask = torch.zeros(B, T, S, dtype=torch.bool, device=x.device)
        t_pos = torch.arange(S, device=x.device).unsqueeze(0)
        tail_mask = (t_pos >= (complete_blks.unsqueeze(1) * self.gs)) & (t_pos <= q_pos.unsqueeze(1))
        sel_mask = sel_mask | tail_mask.unsqueeze(0)
        idx_aux = x.new_zeros(())

        if n_blk > 0:
            blk_keys = ik_all[:, : n_blk * self.gs].view(B, n_blk, self.gs, self.ihd)
            pooled = self.idx_kn(blk_keys.to(work_dtype).mean(dim=2).to(x.dtype))
            b_cos = cos_all[:, 0 : n_blk * self.gs : self.gs]
            b_sin = sin_all[:, 0 : n_blk * self.gs : self.gs]
            _, pooled_r = apply_rope(pooled.unsqueeze(1), pooled.unsqueeze(1), b_cos, b_sin)
            pooled_r = pooled_r.squeeze(1)
            with torch.amp.autocast(device_type=x.device.type, enabled=False):
                raw_dots = torch.matmul(iq.to(work_dtype), pooled_r.to(work_dtype).transpose(-1, -2).unsqueeze(1))
                scores = raw_dots.relu().sum(dim=1) / math.sqrt(self.ihd)
                b_ids = torch.arange(n_blk, device=x.device).unsqueeze(0)
                valid_blk = b_ids < complete_blks.unsqueeze(1)
                scores_masked = scores.masked_fill(~valid_blk.unsqueeze(0), float("-inf"))
                if targets is not None and input_ids is not None and state is None:
                    # R2-5 Fix: Fixed B*T normalization (0.0 on unmatched rows -> ZERO future-target grad coupling!)
                    blk_toks = input_ids[:, : n_blk * self.gs].view(B, n_blk, self.gs)
                    has_tgt = (blk_toks.unsqueeze(1) == targets.unsqueeze(-1).unsqueeze(-1)).any(dim=-1) & valid_blk.unsqueeze(0)
                    has_any = has_tgt.any(dim=-1) & (targets != -100)
                    raw_logits = (raw_dots.sum(dim=1) / math.sqrt(self.ihd)).masked_fill(~valid_blk.unsqueeze(0), float("-inf"))
                    safe_logits = torch.where(has_any.unsqueeze(-1), raw_logits, torch.zeros_like(raw_logits))
                    log_p = F.log_softmax(safe_logits, dim=-1)
                    tgt_cnt = has_tgt.to(work_dtype).sum(dim=-1, keepdim=True).clamp_min(1.0)
                    tgt_dist = has_tgt.to(work_dtype) / tgt_cnt
                    per_pos_ce = -(tgt_dist * log_p.masked_fill(tgt_dist == 0.0, 0.0)).sum(dim=-1)
                    per_pos_ce = torch.where(has_any, per_pos_ce, torch.zeros_like(per_pos_ce))
                    idx_aux = (per_pos_ce.sum() / float(B * T)).to(x.dtype)
                k_blk = min(self.budget // self.gs, n_blk)
                sorted_sc, sorted_b = scores_masked.sort(dim=-1, descending=True, stable=True)
                top_sc, top_b = sorted_sc[..., :k_blk], sorted_b[..., :k_blk]
            tok_offs = torch.arange(self.gs, device=x.device)
            tok_ids = (top_b.unsqueeze(-1) * self.gs + tok_offs).flatten(-2)
            tok_valid = (top_sc != float("-inf")).unsqueeze(-1).expand(-1, -1, -1, self.gs).flatten(-2)
            safe_ids = torch.where(tok_valid, tok_ids, S)
            blk_mask = torch.zeros(B, T, S + 1, dtype=torch.bool, device=x.device)
            blk_mask.scatter_(-1, safe_ids, tok_valid)
            sel_mask = sel_mask | blk_mask[..., :S]

        k_rep = k.repeat_interleave(self.nq // self.nkv, dim=1)
        v_rep = v.repeat_interleave(self.nq // self.nkv, dim=1)
        with torch.amp.autocast(device_type=x.device.type, enabled=False):
            sc_attn = (q.to(work_dtype) @ k_rep.to(work_dtype).transpose(-1, -2)) * (self.hd ** -0.5)
            sc_attn = sc_attn.masked_fill(~sel_mask.unsqueeze(1), float("-inf"))
            attn = (F.softmax(sc_attn, dim=-1) @ v_rep.to(work_dtype)).to(x.dtype)
        out = attn.transpose(1, 2).reshape(B, T, self.nq * self.hd) * torch.sigmoid(gate)
        return self.o_proj(out), idx_aux


class Qwen4MiniMoE(nn.Module):
    def __init__(self, cfg: Qwen4MiniConfig):
        super().__init__()
        D = cfg.d_model
        self.E, self.k = cfg.num_experts, cfg.top_k
        self.router = nn.Linear(D, self.E, bias=False)
        self.exp_gu = nn.Parameter(torch.randn(self.E, 2 * cfg.moe_ff, D) / math.sqrt(D))
        self.exp_dn = nn.Parameter(torch.randn(self.E, D, cfg.moe_ff) / math.sqrt(cfg.moe_ff))
        self.sh_gu = nn.Linear(D, 2 * cfg.shared_ff, bias=False)
        self.sh_dn = nn.Linear(cfg.shared_ff, D, bias=False)
        self.sh_gate = nn.Linear(D, 1, bias=False)

    def forward(self, x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        B, T, D = x.shape
        xf = x.reshape(-1, D)
        work_dtype = torch.float64 if x.dtype == torch.float64 else torch.float32
        r_logits = self.router(xf)
        with torch.amp.autocast(device_type=x.device.type, enabled=False):
            r_probs = F.softmax(r_logits.to(work_dtype), dim=-1)
            top_v, top_i = r_probs.topk(self.k, dim=-1)
            top_v_norm = (top_v / top_v.sum(dim=-1, keepdim=True)).to(xf.dtype)
            # B6 + R2-7 Fix: Strictly causal per-position load-balancing aux using scatter_ (ZERO F.one_hot host sync!)
            oh_flat = torch.zeros(xf.shape[0], self.k, self.E, dtype=work_dtype, device=x.device)
            oh_flat.scatter_(-1, top_i.unsqueeze(-1), 1.0)
            oh_bt = oh_flat.sum(dim=1).view(B, T, self.E)
            rp_bt = r_probs.view(B, T, self.E)
            aux_per_t = self.E * (oh_bt.mean(dim=0) * rp_bt.mean(dim=0)).sum(dim=-1)  # (T,)
            aux = aux_per_t.mean().to(xf.dtype)

        # R2-7 Fix: Fixed-shape batched gather for small-batch/decode (xf.shape[0] <= 16) in ALL dtypes
        # -> ZERO torch.where / nonzero AND ZERO host sync during Qwen4Mini decode!
        if xf.shape[0] <= 16 or (xf.dtype == torch.float64 and xf.shape[0] <= 256):
            gu_w = self.exp_gu[top_i].to(xf.dtype)
            h_gu = torch.matmul(gu_w, xf.unsqueeze(1).unsqueeze(-1)).squeeze(-1)
            g, u = h_gu.chunk(2, dim=-1)
            act = F.silu(g) * u
            dn_w = self.exp_dn[top_i].to(xf.dtype)
            y = torch.matmul(dn_w, act.unsqueeze(-1)).squeeze(-1)
            out = (y * top_v_norm.unsqueeze(-1)).sum(dim=1)
        else:
            out = torch.zeros_like(xf)
            for e in range(self.E):
                tok, kp = torch.where(top_i == e)
                if tok.numel() == 0:
                    continue
                g, u = F.linear(xf[tok], self.exp_gu[e].to(xf.dtype)).chunk(2, dim=-1)
                y = F.linear(F.silu(g) * u, self.exp_dn[e].to(xf.dtype)) * top_v_norm[tok, kp, None]
                out.index_add_(0, tok, y.to(out.dtype))

        sg, su = self.sh_gu(xf).chunk(2, dim=-1)
        sh = torch.sigmoid(self.sh_gate(xf)) * self.sh_dn(F.silu(sg) * su)
        return (out + sh.to(out.dtype)).view(B, T, D), aux


class Qwen4Mini(nn.Module):
    def __init__(self, cfg: Qwen4MiniConfig):
        super().__init__()
        self.cfg = cfg
        self.embed = nn.Embedding(cfg.vocab_size, cfg.d_model)
        self.mixers = nn.ModuleList([Qwen4MiniGDN(cfg) for _ in range(cfg.n_layers - 1)] + [Qwen4MiniQSA(cfg)])
        self.moes = nn.ModuleList([Qwen4MiniMoE(cfg) for _ in range(cfg.n_layers)])
        self.attn_hcs = nn.ModuleList([Qwen4MiniGatedResidual(cfg.d_model, cfg.hc_count, cfg.hc_lowrank) for _ in range(cfg.n_layers)])
        self.mlp_hcs = nn.ModuleList([Qwen4MiniGatedResidual(cfg.d_model, cfg.hc_count, cfg.hc_lowrank) for _ in range(cfg.n_layers)])
        self.final_hc = Qwen4MiniGatedResidual(cfg.d_model, cfg.hc_count, cfg.hc_lowrank, use_combine=False)
        self.final_norm = RMSNorm(cfg.d_model, zero_centered=True)
        self.lm_head = nn.Linear(cfg.d_model, cfg.vocab_size, bias=False)
        self._init_weights()

    def _init_weights(self) -> None:
        nn.init.normal_(self.embed.weight, std=0.02)
        nn.init.normal_(self.lm_head.weight, std=1.0 / math.sqrt(self.cfg.d_model))

    def forward(self, input_ids: torch.Tensor, targets: torch.Tensor | None = None, states: list[dict] | None = None, offset: int = 0):
        B, T = input_ids.shape
        x = self.embed(input_ids).repeat(1, 1, self.cfg.hc_count)
        cos, sin = build_rope_cache(T, self.cfg.partial_rotary_dim, self.cfg.rope_base, x.device, x.dtype, offset=offset)
        aux_total = x.new_zeros(())
        idx_aux_total = x.new_zeros(())
        for i in range(self.cfg.n_layers):
            st_i = states[i] if states is not None else None
            m_in, h_in, inj = self.attn_hcs[i](x)
            if i < self.cfg.n_layers - 1:
                m_out = self.mixers[i](m_in, state=st_i)
            else:
                m_out, idx_aux = self.mixers[i](m_in, cos, sin, state=st_i, offset=offset, input_ids=input_ids, targets=targets)
                idx_aux_total = idx_aux_total + idx_aux
            x = h_in + (m_out.to(h_in.dtype).unsqueeze(-2) * inj.to(h_in.dtype).unsqueeze(-1)).flatten(-2)
            p_in, h_in, inj = self.mlp_hcs[i](x)
            p_out, aux_i = self.moes[i](p_in)
            aux_total = aux_total + aux_i
            x = h_in + (p_out.to(h_in.dtype).unsqueeze(-2) * inj.to(h_in.dtype).unsqueeze(-1)).flatten(-2)
        h_final = self.final_norm(self.final_hc(x))
        logits = self.lm_head(h_final)
        return logits, (self.cfg.router_aux_coef / self.cfg.n_layers) * aux_total + 0.01 * idx_aux_total


class Qwen4MiniStream:
    def __init__(self, model: Qwen4Mini):
        self.m = model
        self.states = [{} for _ in range(model.cfg.n_layers)]
        self.t = 0

    def clone(self) -> "Qwen4MiniStream":
        dup = Qwen4MiniStream(self.m)
        dup.t = self.t
        dup.states = [{k: v.clone() for k, v in s.items()} for s in self.states]
        return dup

    def step(self, token_id: int) -> torch.Tensor:
        inp = torch.tensor([[token_id]], dtype=torch.long, device=self.m.embed.weight.device)
        logits, _ = self.m(inp, states=self.states, offset=self.t)
        self.t += 1
        return logits[0, 0]

    def step_tensor(self, tok_1: torch.Tensor) -> torch.Tensor:
        logits, _ = self.m(tok_1.view(1, 1), states=self.states, offset=self.t)
        self.t += 1
        return logits[0, 0]


# ---------------------------------------------------------------------------
# 4. Static-Shape CUDA-Graph Decode Runners (Zero Host Sync, Exact Parity!)
# ---------------------------------------------------------------------------


class StaticLlamaDecoder:
    """100% static-shape, CUDA-Graph-captureable decoder for LlamaRoPE (fair baseline!)."""

    def __init__(self, model: LlamaRoPE, max_len: int):
        self.m = model
        self.cfg = model.cfg
        self.max_len = int(max_len)
        self.device = model.embed.weight.device
        self.dtype = model.embed.weight.dtype
        self.hd = self.cfg.d_model // self.cfg.n_heads
        self.k_bufs = [
            torch.zeros(1, self.cfg.n_heads, self.max_len, self.hd, dtype=self.dtype, device=self.device)
            for _ in range(self.cfg.n_layers)
        ]
        self.v_bufs = [
            torch.zeros(1, self.cfg.n_heads, self.max_len, self.hd, dtype=self.dtype, device=self.device)
            for _ in range(self.cfg.n_layers)
        ]
        cos_all, sin_all = build_rope_cache(self.max_len, self.hd, self.cfg.rope_base, self.device, self.dtype, offset=0)
        self.cos_tab = cos_all[0]
        self.sin_tab = sin_all[0]
        self.arange_s = torch.arange(self.max_len, device=self.device).view(1, 1, 1, self.max_len)

        self.tok_buf = torch.zeros(1, dtype=torch.long, device=self.device)
        self.pos_buf = torch.zeros(1, dtype=torch.long, device=self.device)
        self.logits_buf = torch.zeros(self.cfg.vocab_size, dtype=self.dtype, device=self.device)
        self.t = 0
        self._graph: Any = None

    @torch.no_grad()
    def prefill(self, tokens: list[int]) -> torch.Tensor:
        T = len(tokens)
        require(0 < T <= self.max_len, f"prefill length {T} out of range (max_len={self.max_len})")
        caches = [[None, None] for _ in range(self.cfg.n_layers)]
        inp = torch.tensor([tokens], dtype=torch.long, device=self.device)
        logits, _ = self.m(inp, kv_caches=caches, offset=0)
        for i in range(self.cfg.n_layers):
            self.k_bufs[i].zero_()
            self.v_bufs[i].zero_()
            self.k_bufs[i][:, :, :T, :].copy_(caches[i][0])
            self.v_bufs[i][:, :, :T, :].copy_(caches[i][1])
        self.t = T
        return logits[0, -1]

    def snapshot_state(self) -> dict[str, Any]:
        return {"t": self.t, "k": [b.clone() for b in self.k_bufs], "v": [b.clone() for b in self.v_bufs]}

    def restore_state(self, snap: dict[str, Any]) -> None:
        self.t = int(snap["t"])
        for i in range(self.cfg.n_layers):
            self.k_bufs[i].copy_(snap["k"][i])
            self.v_bufs[i].copy_(snap["v"][i])

    @torch.no_grad()
    def _static_step_body(self) -> None:
        x = self.m.embed(self.tok_buf).unsqueeze(1)
        cos = self.cos_tab.index_select(0, self.pos_buf).unsqueeze(0)
        sin = self.sin_tab.index_select(0, self.pos_buf).unsqueeze(0)
        mask = self.arange_s <= self.pos_buf.view(1, 1, 1, 1)
        for i, blk in enumerate(self.m.layers):
            h = blk.norm1(x)
            q, k, v = blk.qkv(h).chunk(3, dim=-1)
            q = q.view(1, 1, blk.n_heads, blk.hd).transpose(1, 2)
            k = k.view(1, 1, blk.n_heads, blk.hd).transpose(1, 2)
            v = v.view(1, 1, blk.n_heads, blk.hd).transpose(1, 2)
            q, k = apply_rope(q, k, cos, sin)
            self.k_bufs[i].index_copy_(2, self.pos_buf, k)
            self.v_bufs[i].index_copy_(2, self.pos_buf, v)
            if x.dtype == torch.float64:
                sc = (q @ self.k_bufs[i].transpose(-1, -2)) * (blk.hd ** -0.5)
                sc = sc.masked_fill(~mask, float("-inf"))
                attn = F.softmax(sc, dim=-1) @ self.v_bufs[i]
            else:
                attn = F.scaled_dot_product_attention(q, self.k_bufs[i], self.v_bufs[i], attn_mask=mask)
            x = x + blk.o_proj(attn.transpose(1, 2).reshape(1, 1, self.cfg.d_model))
            gate, up = blk.gate_up(blk.norm2(x)).chunk(2, dim=-1)
            x = x + blk.down(F.silu(gate) * up)
        self.logits_buf.copy_(self.m.lm_head(self.m.final_norm(x))[0, 0])

    @torch.no_grad()
    def capture_cuda_graph(self) -> None:
        require(self.device.type == "cuda", "CUDA required to capture graph")
        snap = self.snapshot_state()
        self.tok_buf.fill_(0)
        self.pos_buf.fill_(min(self.t, self.max_len - 1))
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
        self.restore_state(snap)

    def release_graphs(self) -> None:
        self._graph = None

    @torch.no_grad()
    def step(self, token_id: int) -> torch.Tensor:
        require(self.t < self.max_len, f"StaticLlamaDecoder overflow: t={self.t} >= {self.max_len}")
        self.tok_buf.fill_(token_id)
        self.pos_buf.fill_(self.t)
        if self._graph is not None:
            self._graph.replay()
        else:
            self._static_step_body()
        self.t += 1
        return self.logits_buf

    @torch.no_grad()
    def step_tensor(self, tok_1: torch.Tensor, pos_1: torch.Tensor) -> torch.Tensor:
        require(self.t < self.max_len, f"StaticLlamaDecoder overflow: t={self.t} >= {self.max_len}")
        self.tok_buf.copy_(tok_1)
        self.pos_buf.copy_(pos_1)
        if self._graph is not None:
            self._graph.replay()
        else:
            self._static_step_body()
        self.t += 1
        return self.logits_buf


class StaticFCNetV2Decoder:
    """100% static-shape, CUDA-Graph-captureable decoder for FCNetV2 (fast + rigid-release graphs!)."""

    def __init__(self, model: FCNetV2, max_len: int):
        self.m = model
        self.cfg = model.cfg
        self.max_len = int(max_len)
        self.device = model.embed.weight.device
        self.dtype = model.embed.weight.dtype
        D = self.cfg.d_model
        work_dt = torch.float64 if self.dtype == torch.float64 else torch.float32

        self.conv_bufs = [torch.zeros(self.cfg.conv_kernel, D, dtype=self.dtype, device=self.device) for _ in range(self.cfg.n_layers)]
        self.hd_states = [
            torch.zeros(1, self.cfg.hd_heads, self.cfg.hd_head_dim, self.cfg.hd_head_dim, dtype=work_dt, device=self.device)
            for _ in range(self.cfg.n_layers)
        ]
        self.k_bufs: dict[int, torch.Tensor] = {}
        self.v_bufs: dict[int, torch.Tensor] = {}
        for i, blk in enumerate(model.blocks):
            if blk.attn is not None:
                kb = torch.zeros(1, self.cfg.attn_heads, self.max_len + 1, self.cfg.attn_head_dim, dtype=self.dtype, device=self.device)
                vb = torch.zeros(1, self.cfg.attn_heads, self.max_len + 1, self.cfg.attn_head_dim, dtype=self.dtype, device=self.device)
                kb[0, :, 0, :].copy_(blk.attn.null_k.detach())
                vb[0, :, 0, :].copy_(blk.attn.null_v.detach())
                self.k_bufs[i] = kb
                self.v_bufs[i] = vb

        self.f_ring = torch.zeros(3, D, dtype=self.dtype, device=self.device)
        self.z_k = torch.zeros(self.cfg.n_views, D, dtype=self.dtype, device=self.device)
        self.z_v = torch.zeros(self.cfg.n_views, D, dtype=self.dtype, device=self.device)
        self.arange_s = torch.arange(self.max_len + 1, device=self.device).view(1, 1, 1, self.max_len + 1)

        self.tok_buf = torch.zeros(1, dtype=torch.long, device=self.device)
        self.slot_buf = torch.ones(1, dtype=torch.long, device=self.device)
        self.logits_buf = torch.zeros(self.cfg.vocab_size, dtype=self.dtype, device=self.device)
        self.t = 0
        self._graph_fast: Any = None
        self._graph_release: Any = None

    @torch.no_grad()
    def prefill(self, tokens: list[int]) -> torch.Tensor:
        T = len(tokens)
        require(0 < T <= self.max_len, f"prefill length {T} out of range (max_len={self.max_len})")
        m = self.m
        cfg = self.cfg
        inp = torch.tensor([tokens], dtype=torch.long, device=self.device)
        x = m.embed(inp)
        last_kv: tuple[torch.Tensor, torch.Tensor] | None = None

        for i, blk in enumerate(m.blocks):
            self.conv_bufs[i].zero_()
            n_c = min(cfg.conv_kernel, T)
            self.conv_bufs[i][-n_c:].copy_(x[0, T - n_c :])
            need_kv = blk.attn is not None
            x, _, kv_i, hd_st, _ = blk(x, compute_entropy=False, return_kv=need_kv, return_hd_state=True)
            require(hd_st is not None, "Expected HD state")
            self.hd_states[i].copy_(hd_st)
            if need_kv and kv_i is not None:
                k_all, v_all = kv_i
                self.k_bufs[i].zero_()
                self.v_bufs[i].zero_()
                self.k_bufs[i][:, :, : T + 1, :].copy_(k_all)
                self.v_bufs[i][:, :, : T + 1, :].copy_(v_all)
                if i == cfg.n_layers - 1:
                    last_kv = kv_i

        self.f_ring.zero_()
        n_f = min(3, T)
        for lag in range(n_f):
            self.f_ring[lag].copy_(x[0, T - 1 - lag])

        if m.compiler is not None:
            require(last_kv is not None, "Expected last KV")
            k_all, v_all = last_kv
            C = cfg.frame_size
            n_rel = T // C
            if n_rel > 0:
                last_b = C * n_rel - 1
                loc_views = torch.stack([x[0, last_b], x[0, last_b - 2]], dim=0)
                f_b = x[0, last_b]
                t_slow = m.compiler._slow_temp_scale(k_all.dtype).view(m.compiler.r_ret, 1)
                qs = m.compiler.qs_norm(m.compiler.q_slow_proj(f_b).view(m.compiler.r_ret, m.compiler.dk)).to(k_all.dtype) * t_slow
                k_sub = k_all[0, : m.compiler.r_ret, : last_b + 2, :]
                v_sub = v_all[0, : m.compiler.r_ret, : last_b + 2, :]
                if self.dtype == torch.float64:
                    sc = (qs.unsqueeze(1) @ k_sub.transpose(-1, -2)).squeeze(1)
                    ret_v = (F.softmax(sc, dim=-1).unsqueeze(1) @ v_sub).squeeze(1)
                else:
                    ret_v = F.scaled_dot_product_attention(qs.unsqueeze(1), k_sub, v_sub, scale=1.0).squeeze(1)
                ret_views = m.compiler.slow_mem_out(ret_v).to(x.dtype)
                views = torch.cat((loc_views, ret_views), dim=0)
                zk, zv = m.compiler.compile_views(views, f_b)
                self.z_k.copy_(zk)
                self.z_v.copy_(zv)
            else:
                self.z_k.zero_()
                self.z_v.zero_()
            h_last = m.compiler.apply_compiled(x[0, -1], self.z_k, self.z_v)
        else:
            h_last = x[0, -1]

        self.t = T
        return m.lm_head(m.final_norm(h_last))

    def snapshot_state(self) -> dict[str, Any]:
        return {
            "t": self.t,
            "conv": [b.clone() for b in self.conv_bufs],
            "hd": [s.clone() for s in self.hd_states],
            "k": {i: b.clone() for i, b in self.k_bufs.items()},
            "v": {i: b.clone() for i, b in self.v_bufs.items()},
            "f_ring": self.f_ring.clone(),
            "z_k": self.z_k.clone(),
            "z_v": self.z_v.clone(),
        }

    def restore_state(self, snap: dict[str, Any]) -> None:
        self.t = int(snap["t"])
        for i in range(self.cfg.n_layers):
            self.conv_bufs[i].copy_(snap["conv"][i])
            self.hd_states[i].copy_(snap["hd"][i])
        for i in self.k_bufs:
            self.k_bufs[i].copy_(snap["k"][i])
            self.v_bufs[i].copy_(snap["v"][i])
        self.f_ring.copy_(snap["f_ring"])
        self.z_k.copy_(snap["z_k"])
        self.z_v.copy_(snap["z_v"])

    @torch.no_grad()
    def _static_step_body(self, do_release: bool) -> None:
        m = self.m
        x_t = m.embed(self.tok_buf)[0]
        mask = self.arange_s <= self.slot_buf.view(1, 1, 1, 1)
        for i, blk in enumerate(m.blocks):
            shifted = self.conv_bufs[i][1:].clone()
            self.conv_bufs[i][:-1].copy_(shifted)
            self.conv_bufs[i][-1].copy_(x_t)
            x_conv = (self.conv_bufs[i] * blk.conv.weight.to(x_t.dtype).squeeze(1).T).sum(dim=0)
            h = blk.conv_norm(x_t + x_conv)
            hd_out, st_new = blk.hd.step(h.unsqueeze(0), self.hd_states[i])
            self.hd_states[i].copy_(st_new)
            h = blk.hd_norm(h + hd_out.squeeze(0).to(h.dtype))

            if blk.attn is not None and blk.attn_norm is not None:
                q_t, k_t, v_t = blk.attn.project_qkv(h.view(1, 1, -1))
                self.k_bufs[i].index_copy_(2, self.slot_buf, k_t)
                self.v_bufs[i].index_copy_(2, self.slot_buf, v_t)
                if x_t.dtype == torch.float64:
                    sc = (q_t @ self.k_bufs[i].transpose(-1, -2)).masked_fill(~mask, float("-inf"))
                    attn = F.softmax(sc, dim=-1) @ self.v_bufs[i]
                else:
                    attn = F.scaled_dot_product_attention(q_t, self.k_bufs[i], self.v_bufs[i], attn_mask=mask, scale=1.0)
                a_out = blk.attn.o_proj(attn.reshape(-1).to(h.dtype))
                h = blk.attn_norm(h + a_out)

            if blk.mlp is not None and blk.mlp_norm is not None:
                h = blk.mlp_norm(h + blk.mlp(h).to(h.dtype))
            x_t = h

        f_prev = self.f_ring[:-1].clone()
        self.f_ring[1:].copy_(f_prev)
        self.f_ring[0].copy_(x_t)

        if m.compiler is not None:
            if do_release:
                loc_views = self.f_ring.index_select(0, m.compiler.local_lags)
                t_slow = m.compiler._slow_temp_scale(x_t.dtype).view(1, m.compiler.r_ret, 1, 1)
                qs = m.compiler.qs_norm(m.compiler.q_slow_proj(x_t).view(1, 1, m.compiler.r_ret, m.compiler.dk)).transpose(1, 2).to(x_t.dtype) * t_slow
                k_sub = self.k_bufs[self.cfg.n_layers - 1][:, : m.compiler.r_ret, :, :]
                v_sub = self.v_bufs[self.cfg.n_layers - 1][:, : m.compiler.r_ret, :, :]
                if x_t.dtype == torch.float64:
                    sc = (qs @ k_sub.transpose(-1, -2)).masked_fill(~mask, float("-inf"))
                    ret_v = (F.softmax(sc, dim=-1) @ v_sub)[0, :, 0, :]
                else:
                    ret_v = F.scaled_dot_product_attention(qs, k_sub, v_sub, attn_mask=mask, scale=1.0)[0, :, 0, :]
                ret_views = m.compiler.slow_mem_out(ret_v).to(x_t.dtype)
                views = torch.cat((loc_views, ret_views), dim=0)
                zk, zv = m.compiler.compile_views(views, x_t)
                self.z_k.copy_(zk)
                self.z_v.copy_(zv)
            x_t = m.compiler.apply_compiled(x_t, self.z_k, self.z_v)

        self.logits_buf.copy_(m.lm_head(m.final_norm(x_t)))

    @torch.no_grad()
    def capture_cuda_graphs(self) -> None:
        require(self.device.type == "cuda", "CUDA required to capture graphs")
        snap = self.snapshot_state()
        self.tok_buf.fill_(0)
        self.slot_buf.fill_(min(self.t + 1, self.max_len))
        s = torch.cuda.Stream()
        s.wait_stream(torch.cuda.current_stream())
        with torch.cuda.stream(s):
            for _ in range(3):
                self._static_step_body(do_release=False)
                if self.m.compiler is not None:
                    self._static_step_body(do_release=True)
        torch.cuda.current_stream().wait_stream(s)
        self._graph_fast = torch.cuda.CUDAGraph()
        with torch.cuda.graph(self._graph_fast):
            self._static_step_body(do_release=False)
        if self.m.compiler is not None:
            self._graph_release = torch.cuda.CUDAGraph()
            with torch.cuda.graph(self._graph_release):
                self._static_step_body(do_release=True)
        torch.cuda.synchronize()
        self.restore_state(snap)

    def release_graphs(self) -> None:
        self._graph_fast = None
        self._graph_release = None

    @torch.no_grad()
    def step(self, token_id: int) -> tuple[torch.Tensor, bool]:
        require(self.t < self.max_len, f"StaticFCNetV2Decoder overflow: t={self.t} >= {self.max_len}")
        do_rel = (self.m.compiler is not None) and ((self.t % self.cfg.frame_size) == (self.cfg.frame_size - 1))
        self.tok_buf.fill_(token_id)
        self.slot_buf.fill_(self.t + 1)
        if do_rel:
            if self._graph_release is not None:
                self._graph_release.replay()
            else:
                self._static_step_body(do_release=True)
        else:
            if self._graph_fast is not None:
                self._graph_fast.replay()
            else:
                self._static_step_body(do_release=False)
        self.t += 1
        return self.logits_buf, do_rel

    @torch.no_grad()
    def step_tensor(self, tok_1: torch.Tensor, slot_1: torch.Tensor) -> tuple[torch.Tensor, bool]:
        require(self.t < self.max_len, f"StaticFCNetV2Decoder overflow: t={self.t} >= {self.max_len}")
        do_rel = (self.m.compiler is not None) and ((self.t % self.cfg.frame_size) == (self.cfg.frame_size - 1))
        self.tok_buf.copy_(tok_1)
        self.slot_buf.copy_(slot_1)
        if do_rel:
            if self._graph_release is not None:
                self._graph_release.replay()
            else:
                self._static_step_body(do_release=True)
        else:
            if self._graph_fast is not None:
                self._graph_fast.replay()
            else:
                self._static_step_body(do_release=False)
        self.t += 1
        return self.logits_buf, do_rel


# ---------------------------------------------------------------------------
# 5. Registry, Parameter Audit, & Dual Algorithmic + Executed MAC Ledger (B7, B9)
# ---------------------------------------------------------------------------

STAGE2_ARMS = ("llama", "qwen4_mini", "fc_static_deep", "fc_v2_no_comp", "fc_net_v2")


def build_arm_v2(arm: str) -> nn.Module:
    """Build any Stage-2 arm with <=0.031% parameter parity around 962,944 params."""
    if arm == "llama":
        return LlamaRoPE(LlamaConfig())
    if arm == "qwen4_mini":
        return Qwen4Mini(Qwen4MiniConfig())
    if arm == "fc_static_deep":
        return FCNetV2(FCNetV2Config(attn_layers=(3,), mlp_hidden=451, use_compiler=False))
    if arm == "fc_v2_no_comp":
        return FCNetV2(FCNetV2Config(attn_layers=(1, 3), mlp_hidden=408, use_compiler=False))
    if arm == "fc_net_v2":
        return FCNetV2(FCNetV2Config(attn_layers=(1, 3), mlp_hidden=408, use_compiler=True, compiler_hidden=331))
    raise ValueError(f"Unknown Stage-2 arm: {arm}")


def count_params(model: nn.Module) -> int:
    return sum(p.numel() for p in model.parameters() if p.requires_grad)


def charged_train_macs_per_seq_v2(
    arm: str,
    t: int,
    executed: bool = False,
    llama_dense_sdpa_fallback: bool = False,
) -> int:
    """B7 + B9 Fix: Exact dual algorithmic & kernel-estimated executed forward MACs per sequence.

    Conventions:
      - Algorithmic (executed=False): exact mathematical causal work (used for equal-work budget).
      - Executed (executed=True): includes ALL explicit chunk UT matmuls (3 * cs^2 * hd), BOTH
        unit-lower-triangular solves (2 * (cs*(cs-1)//2) * hd = cs*(cs-1)*hd per head per padded
        chunk!), padded-chunk state updates (nc * cs), explicit dense causal attention masks on
        FCNetV2 & Qwen4Mini, and optional llama_dense_sdpa_fallback (default False assumes Flash/
        MemEff causal SDPA skipping the upper triangle; set True to inspect dense math fallback!).
    """
    cs = 32
    nc = (t + cs - 1) // cs if t > 0 else 0
    t_pad = nc * cs
    if arm == "llama":
        att_pairs = (t * t) if (executed and llama_dense_sdpa_fallback) else (t * (t + 1) // 2)
        return t * (5 * (4 * 128 * 128 + 3 * 128 * 296) + 128 * 256) + 5 * 2 * 128 * att_pairs
    if arm == "qwen4_mini":
        # 3 GDN layers (nv=8, hd=16) + 1 QSA + 4 MoE + HC
        rec_state_tok = 3 * 3 * (8 * 16 * 16)
        fixed_non_rec = (
            3 * (128 * 528 + 256 * 4)
            + 128 * 592
            + 9 * 2 * 512 * 16 + 8 * 512 * 4
            + 4 * 128 * (8 + 1 + 3 * 3 * 32)
            + 128 * 256
        )
        if executed:
            # Padded chunks: 3 layers x 8 v-heads x nc chunks:
            #   - 3 explicit (cs, cs) matmuls per chunk (kb@k^T, q@k^T, intra@vn)
            #   - 2 unit-lower-triangular solves per chunk = cs*(cs-1)*hd (B9 Fix!)
            #   - padded-chunk inter/state updates over t_pad tokens
            gdn_chunk_mm = 3 * 3 * nc * 8 * cs * cs * 16
            gdn_tri_solve = 3 * nc * 8 * cs * (cs - 1) * 16
            idx = 96 * t * (t // 4)
            att = 2 * 128 * t * t
            return t * fixed_non_rec + t_pad * rec_state_tok + gdn_chunk_mm + gdn_tri_solve + idx + att
        idx = 96 * sum(i // 4 for i in range(1, t + 1))
        att = 2 * 128 * sum(min(64, i - i % 4) + i % 4 for i in range(1, t + 1))
        return t * (fixed_non_rec + rec_state_tok) + idx + att

    if arm in ("fc_static_deep", "fc_v2_no_comp", "fc_net_v2"):
        if arm == "fc_static_deep":
            cfg = FCNetV2Config(attn_layers=(3,), mlp_hidden=451, use_compiler=False)
        elif arm == "fc_v2_no_comp":
            cfg = FCNetV2Config(attn_layers=(1, 3), mlp_hidden=408, use_compiler=False)
        else:
            cfg = FCNetV2Config(attn_layers=(1, 3), mlp_hidden=408, use_compiler=True, compiler_hidden=331)

        D, V = cfg.d_model, cfg.vocab_size
        sd = cfg.hd_heads * cfg.hd_head_dim
        hd_proj_tok = cfg.conv_kernel * D + D * (3 * sd + 2 * cfg.hd_heads) + sd * D
        hd_state_tok = cfg.hd_heads * 3 * (cfg.hd_head_dim ** 2)
        n_attn = len(cfg.attn_layers)
        attn_proj_tok = 4 * D * (cfg.attn_heads * cfg.attn_head_dim)
        attn_pairs = (t * (t + 1)) if executed else (t * (t + 3) // 2)
        attn_seq = n_attn * attn_pairs * cfg.attn_heads * (2 * cfg.attn_head_dim)

        chunk_mm = (cfg.n_layers * 3 * nc * cfg.hd_heads * cs * cs * cfg.hd_head_dim) if executed else 0
        # B9 Fix: Add BOTH unit-lower-triangular solves = n_layers * nc * hd_heads * cs * (cs - 1) * hd_head_dim!
        tri_solve = (cfg.n_layers * nc * cfg.hd_heads * cs * (cs - 1) * cfg.hd_head_dim) if executed else 0

        n_mlp = cfg.n_layers - (1 if cfg.use_compiler else 0)
        mlp_tok = n_mlp * 3 * D * cfg.mlp_hidden
        state_toks = t_pad if executed else t
        total = (
            t * (cfg.n_layers * hd_proj_tok + n_attn * attn_proj_tok + mlp_tok + D * V)
            + state_toks * (cfg.n_layers * hd_state_tok)
            + attn_seq
            + chunk_mm
            + tri_solve
        )

        if cfg.use_compiler:
            n_rel = t // cfg.frame_size
            r_ret = cfg.n_views - cfg.n_local_views
            total += t * (2 * cfg.n_views * D + D * D)
            slow_rel = D * (r_ret * cfg.attn_head_dim) + (r_ret * cfg.attn_head_dim) * D + cfg.n_views * 3 * D * cfg.compiler_hidden
            total += n_rel * slow_rel
            if executed:
                slow_attn = n_rel * (t + 1) * r_ret * (2 * cfg.attn_head_dim)
            else:
                pref_sum = sum(cfg.frame_size * m + cfg.frame_size + 1 for m in range(n_rel))
                slow_attn = pref_sum * r_ret * (2 * cfg.attn_head_dim)
            total += slow_attn
        return total
    raise ValueError(f"Unknown Stage-2 arm: {arm}")
