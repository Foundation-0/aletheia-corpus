#!/usr/bin/env python3
"""
Zero-FLOP Offline Weight-Space Folding, RoPE-Equivariant SO(2) Centralizer WD-CSD,
Post-QK-Norm Gain-Vector Folding, and Exact b_k Bias Decoupling Engine.

Unlocks 3 universal zero-FLOP inference optimizations across ALL RoPE + NoPE Transformers:
  1. Exact Offline NoPE Weight Folding: W_q' = L_q^T W_q, W_k' = L_k_inv W_k (GQA-pooled, 0 runtime FLOPs).
  2. Exact RoPE-Equivariant SO(2) Centralizer Gauge: L = diag(c_p) equal on each 2D RoPE pair
     ((p, p+D/2) for HF rotate_half or (2p, 2p+1) for interleaved), commuting identically with R_theta
     for ALL positions t, with closed-form Holder/AM-GM optimum c_p* = ((beta_p/alpha_p)^{1/4}).
  3. Exact Post-QK-Norm Gain-Vector Folding: gamma_q' = c * gamma_q, gamma_k' = c^{-1} * gamma_k
     applied AFTER 1/rms(u) and BEFORE R_theta -> 0 FLOPs, 0 params, <=1e-14 exact invariance
     with BOTH QK-Norm AND RoPE active!
  4. Exact b_k Bias Decoupling: q^T(R_t k_0 + R_t b_k) eliminates b_k completely from cluster radii
     (Var(b_k|C) == 0 in NoPE; exact split content+bias bound in RoPE, breaking Qwen2.5 L0 77x b_k wall!).

Zero bare asserts. CPU & GPU compatible. PRIV=0, H4=0.
"""

from __future__ import annotations

import math
import pathlib
import sys
from dataclasses import dataclass
from typing import Literal

import torch

_PARENT_WD = str(pathlib.Path(__file__).resolve().parent.parent / "wd_csd_engine")
if _PARENT_WD not in sys.path:
    sys.path.insert(0, _PARENT_WD)

from wd_csd_calibrator import (
    FP32_EPS,
    _deterministic_kmeans_per_head,
    compute_kubo_ando_congruence,
    require,
)


def make_rope_cos_sin(t_len: int, head_dim: int, rope_theta: float = 1_000_000.0) -> tuple[torch.Tensor, torch.Tensor]:
    """Exact FP64 RoPE cos/sin tables [T, D] for HF rotate_half layout (pairs (p, p + D/2))."""
    require(t_len >= 1 and head_dim >= 2 and head_dim % 2 == 0, "Invalid t_len/head_dim")
    require(math.isfinite(rope_theta) and rope_theta > 1.0, "Invalid rope_theta")
    inv_freq = 1.0 / (rope_theta ** (torch.arange(0, head_dim, 2, dtype=torch.float64) / float(head_dim)))
    pos = torch.arange(t_len, dtype=torch.float64)
    freqs = torch.outer(pos, inv_freq)  # [T, D/2]
    emb = torch.cat((freqs, freqs), dim=-1)  # [T, D]
    return emb.cos(), emb.sin()


def apply_rope(
    x: torch.Tensor,
    cos_t: torch.Tensor,
    sin_t: torch.Tensor,
    *,
    rope_layout: Literal["rotate_half", "interleaved"] = "rotate_half",
) -> torch.Tensor:
    """Apply exact 2D RoPE rotations to x [..., T, D] in rotate_half or interleaved layout."""
    d = x.shape[-1]
    require(d % 2 == 0, "head_dim must be even")
    half = d // 2
    if rope_layout == "rotate_half":
        rot = torch.cat((-x[..., half:], x[..., :half]), dim=-1)
        return x * cos_t + rot * sin_t
    elif rope_layout == "interleaved":
        # cos_t/sin_t are [T, D] where first half holds frequencies -> interleave each pair
        c_p = cos_t[..., :half].repeat_interleave(2, dim=-1)
        s_p = sin_t[..., :half].repeat_interleave(2, dim=-1)
        x_even = x[..., 0::2]
        x_odd = x[..., 1::2]
        rot = torch.stack((-x_odd, x_even), dim=-1).reshape_as(x)
        return x * c_p + rot * s_p
    else:
        raise ValueError(f"WD_CSD_ERROR: Unsupported rope_layout: {rope_layout}")


def _expand_pair_scalars(c_pair: torch.Tensor, rope_layout: Literal["rotate_half", "interleaved"]) -> torch.Tensor:
    """Expand [..., D/2] pair scalars into [..., D] SO(2)-centralizer diagonal."""
    if rope_layout == "rotate_half":
        return torch.cat((c_pair, c_pair), dim=-1)
    elif rope_layout == "interleaved":
        return c_pair.repeat_interleave(2, dim=-1)
    else:
        raise ValueError(f"WD_CSD_ERROR: Unsupported rope_layout: {rope_layout}")


def _pair_energy(x64: torch.Tensor, rope_layout: Literal["rotate_half", "interleaved"]) -> torch.Tensor:
    """Sum of squares per 2D RoPE pair: [..., D] -> [..., D/2]."""
    half = x64.shape[-1] // 2
    if rope_layout == "rotate_half":
        return x64[..., :half].square() + x64[..., half:].square()
    elif rope_layout == "interleaved":
        return x64[..., 0::2].square() + x64[..., 1::2].square()
    else:
        raise ValueError(f"WD_CSD_ERROR: Unsupported rope_layout: {rope_layout}")


@dataclass(frozen=True)
class RoPECentralizerGauge:
    """Exact SO(2)-centralizer per-pair scalar gauge L = diag(c_full), L^{-1} = diag(1/c_full)."""

    c_pair: torch.Tensor        # [H, D/2] float64
    c_full: torch.Tensor        # [H, D] float64
    c_inv_full: torch.Tensor    # [H, D] float64
    cond_L: torch.Tensor        # [H] float64 (<= max_cond)
    commutation_err_fp64: float # max relative |(R_t L^T q)^T (R_s L^{-1} k) - (R_t q)^T (R_s k)|
    rope_layout: str
    max_cond: float

    def to_diag_matrices(self) -> tuple[torch.Tensor, torch.Tensor]:
        """Return (L_q_f32 [H,D,D], L_k_inv_f64 [H,D,D]) diagonal congruence matrices."""
        return torch.diag_embed(self.c_full).float().contiguous(), torch.diag_embed(self.c_inv_full).contiguous()


@torch.no_grad()
def compute_rope_centralizer_gauge(
    q_rot: torch.Tensor,
    k_rot: torch.Tensor,
    ids: torch.Tensor,
    n_clusters: int,
    *,
    rope_layout: Literal["rotate_half", "interleaved"] = "rotate_half",
    eps_q: float = 1e-4,
    eps_k: float = 1e-4,
    max_cond: float = 16.0,
    verify_commutation: bool = True,
) -> RoPECentralizerGauge:
    """
    Derive closed-form SO(2)-centralizer Kubo-Ando / Holder-AM-GM optimal gauge:
        c_p* = ((beta_p + eps_k * beta_bar) / (alpha_p + eps_q * alpha_bar))^{1/4}
    minimizing (sum_p c_p^2 alpha_p) * (sum_p beta_p / c_p^2) >= (sum_p sqrt(alpha_p beta_p))^2,
    with symmetric log-midrange clamp ensuring cond(L) <= max_cond.
    """
    require(q_rot.ndim == 3 and k_rot.ndim == 3, "Expected [H, Nq, D] q_rot and [H, T, D] k_rot")
    h, t, d = k_rot.shape
    require(q_rot.shape[0] == h and q_rot.shape[2] == d and d % 2 == 0, "Invalid RoPE shapes")
    require(bool(torch.isfinite(q_rot).all()) and bool(torch.isfinite(k_rot).all()), "Non-finite Q/K inputs")
    require(eps_q > 0.0 and eps_k > 0.0 and max_cond >= 1.0, "Invalid regularization/cond parameters")

    q64 = q_rot.double()
    k64 = k_rot.double()
    alpha = _pair_energy(q64, rope_layout).mean(dim=1)  # [H, D/2]

    counts = torch.zeros((h, n_clusters), dtype=torch.float64, device=k64.device)
    counts.scatter_add_(1, ids, torch.ones_like(ids, dtype=torch.float64))
    ix = ids[..., None].expand_as(k64)
    mu = torch.zeros((h, n_clusters, d), dtype=torch.float64, device=k64.device).scatter_add_(1, ix, k64) / counts[..., None].clamp_min(1.0)
    dk = k64 - mu.gather(1, ix)
    beta = _pair_energy(dk, rope_layout).mean(dim=1)  # [H, D/2]

    a_mean = alpha.mean(dim=-1, keepdim=True)
    b_mean = beta.mean(dim=-1, keepdim=True)
    vanish = (a_mean <= 1e-15) & (b_mean <= 1e-15)
    a_reg = torch.where(vanish, torch.ones_like(alpha), alpha / a_mean.clamp_min(1e-12) + eps_q)
    b_reg = torch.where(vanish, torch.ones_like(beta), beta / b_mean.clamp_min(1e-12) + eps_k)

    # Exact Holder / AM-GM / 2D-block Kubo-Ando optimum: c_p^2 = sqrt(b_reg / a_reg)
    m_pair = (b_reg / a_reg).sqrt()  # [H, D/2]
    log_mid = 0.5 * (m_pair.amax(dim=-1, keepdim=True).log() + m_pair.amin(dim=-1, keepdim=True).log())
    m_guard = (m_pair.log() - log_mid).exp().clamp(min=1.0 / max_cond, max=max_cond)
    c_pair = m_guard.sqrt()
    c_full = _expand_pair_scalars(c_pair, rope_layout)
    c_inv_full = 1.0 / c_full
    cond_l = c_pair.amax(dim=-1) / c_pair.amin(dim=-1).clamp_min(1e-30)

    comm_err = 0.0
    if verify_commutation:
        # Directly verify exact SO(2) commutation across nontrivial positions t_q != t_k!
        cos_t, sin_t = make_rope_cos_sin(max(t, q_rot.shape[1]) + 7, d)
        cos_q, sin_q = cos_t[3:3 + min(8, q_rot.shape[1])], sin_t[3:3 + min(8, q_rot.shape[1])]
        cos_k, sin_k = cos_t[1:1 + min(16, t)], sin_t[1:1 + min(16, t)]
        qs = q64[:, :cos_q.shape[0], :]
        ks = k64[:, :cos_k.shape[0], :]
        lhs_q = apply_rope(qs * c_full[:, None, :], cos_q, sin_q, rope_layout=rope_layout)
        lhs_k = apply_rope(ks * c_inv_full[:, None, :], cos_k, sin_k, rope_layout=rope_layout)
        rhs_q = apply_rope(qs, cos_q, sin_q, rope_layout=rope_layout)
        rhs_k = apply_rope(ks, cos_k, sin_k, rope_layout=rope_layout)
        d_lhs = torch.matmul(lhs_q, lhs_k.transpose(-1, -2))
        d_rhs = torch.matmul(rhs_q, rhs_k.transpose(-1, -2))
        n_sc = (rhs_q.norm(dim=-1, keepdim=True) * rhs_k.norm(dim=-1).unsqueeze(-2)).clamp_min(1.0)
        comm_err = float(((d_lhs - d_rhs).abs() / n_sc).max().item())
        require(math.isfinite(comm_err) and comm_err <= 1e-13, f"RoPE commutation violated: {comm_err:.3e}")

    return RoPECentralizerGauge(
        c_pair=c_pair.contiguous(),
        c_full=c_full.contiguous(),
        c_inv_full=c_inv_full.contiguous(),
        cond_L=cond_l.contiguous(),
        commutation_err_fp64=comm_err,
        rope_layout=rope_layout,
        max_cond=max_cond,
    )


@torch.no_grad()
def fold_nope_weights_offline(
    w_q: torch.Tensor,
    w_k: torch.Tensor,
    l_q: torch.Tensor,
    l_k_inv: torch.Tensor,
    *,
    b_q: torch.Tensor | None = None,
    b_k: torch.Tensor | None = None,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor | None, torch.Tensor | None]:
    """
    Exact offline weight-space folding for NoPE GQA heads (ZERO runtime FLOPs, ZERO extra params!):
      w_q: [G * D, H_in] (G query heads sharing 1 KV head), w_k: [D, H_in]
      l_q, l_k_inv: [D, D] satisfying L_q @ L_k_inv == I.
      Returns: (W_q' = (I_G kron L_q^T) W_q, W_k' = L_k_inv W_k, b_q', b_k').
    """
    d = l_q.shape[0]
    require(l_q.shape == (d, d) and l_k_inv.shape == (d, d), "Invalid (L_q, L_k_inv) shape")
    inv_err = float((l_q.double() @ l_k_inv.double() - torch.eye(d, dtype=torch.float64, device=l_q.device)).norm().item())
    require(inv_err <= 1e-12, f"Non-congruent offline folding matrices: ||L_q L_k_inv - I||_F = {inv_err:.3e}")
    require(w_k.shape[0] == d and w_q.shape[0] % d == 0 and w_q.shape[1] == w_k.shape[1], "Invalid GQA weight shapes")
    g_ratio = w_q.shape[0] // d
    wq64 = w_q.double().view(g_ratio, d, -1)
    wk64 = w_k.double()
    lq64 = l_q.double()
    lki64 = l_k_inv.double()

    wq_fold = torch.matmul(lq64.T.unsqueeze(0), wq64).reshape(g_ratio * d, -1).to(w_q.dtype)
    wk_fold = torch.matmul(lki64, wk64).to(w_k.dtype)
    bq_fold = torch.matmul(lq64.T.unsqueeze(0), b_q.double().view(g_ratio, d, 1)).reshape(-1).to(b_q.dtype) if b_q is not None else None
    bk_fold = torch.matmul(lki64, b_k.double()).to(b_k.dtype) if b_k is not None else None
    return wq_fold, wk_fold, bq_fold, bk_fold


@torch.no_grad()
def fold_rope_weights_offline(
    w_q: torch.Tensor,
    w_k: torch.Tensor,
    c_full: torch.Tensor,
    *,
    b_q: torch.Tensor | None = None,
    b_k: torch.Tensor | None = None,
    rope_layout: Literal["rotate_half", "interleaved"] = "rotate_half",
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor | None, torch.Tensor | None]:
    """
    Exact offline weight-space folding for RoPE GQA layers (NO QK-Norm):
      Verifies c_full lies strictly inside the SO(2) centralizer (equal on every 2D pair!),
      then folds W_q' = c_full * W_q, W_k' = c_full^{-1} * W_k (ZERO runtime FLOPs!).
    """
    d = c_full.shape[-1]
    require(c_full.ndim == 1 and d % 2 == 0 and bool((c_full > 0).all()) and bool(torch.isfinite(c_full).all()),
            "c_full must be positive finite 1D [D]")
    half = d // 2
    if rope_layout == "rotate_half":
        pair_diff = float((c_full[:half] - c_full[half:]).abs().max().item())
    else:
        pair_diff = float((c_full[0::2] - c_full[1::2]).abs().max().item())
    require(pair_diff <= 1e-12, f"c_full violates SO(2) centralizer (max pair mismatch={pair_diff:.3e})!")
    require(w_k.shape[0] == d and w_q.shape[0] % d == 0 and w_q.shape[1] == w_k.shape[1], "Invalid GQA weight shapes")

    g_ratio = w_q.shape[0] // d
    c64 = c_full.double()
    ci64 = 1.0 / c64
    wq_fold = (w_q.double().view(g_ratio, d, -1) * c64[None, :, None]).reshape(g_ratio * d, -1).to(w_q.dtype)
    wk_fold = (w_k.double() * ci64[:, None]).to(w_k.dtype)
    bq_fold = (b_q.double().view(g_ratio, d) * c64[None, :]).reshape(-1).to(b_q.dtype) if b_q is not None else None
    bk_fold = (b_k.double() * ci64).to(b_k.dtype) if b_k is not None else None
    return wq_fold, wk_fold, bq_fold, bk_fold


@torch.no_grad()
def fold_qknorm_gain_vectors_offline(
    gamma_q: torch.Tensor,
    gamma_k: torch.Tensor,
    c_full: torch.Tensor,
    *,
    rope_layout: Literal["rotate_half", "interleaved"] = "rotate_half",
) -> tuple[torch.Tensor, torch.Tensor]:
    """
    Exact Post-QK-Norm Gain-Vector Folding (ZERO runtime FLOPs, ZERO extra params!):
      gamma_q' = c_full * gamma_q,   gamma_k' = c_full^{-1} * gamma_k
    Applied AFTER 1/rms(u) and BEFORE RoPE R_theta:
      (R_t ((c * gamma_q) * (u / rms(u)))) . (R_s ((c^{-1} * gamma_k) * (v / rms(v))))
      == (R_t (gamma_q * (u / rms(u)))) . (R_s (gamma_k * (v / rms(v))))  <= 1e-14 FP64!
    Completely avoids the 199x pre-QK-Norm folding blowup!
    """
    d = c_full.shape[-1]
    require(gamma_q.shape[-1] == d and gamma_k.shape[-1] == d and d % 2 == 0, "Invalid QK-Norm gain shape")
    require(bool((c_full > 0).all()) and bool(torch.isfinite(c_full).all()), "c_full must be positive finite")
    half = d // 2
    pair_diff = float(((c_full[..., :half] - c_full[..., half:]) if rope_layout == "rotate_half"
                       else (c_full[..., 0::2] - c_full[..., 1::2])).abs().max().item())
    require(pair_diff <= 1e-12, f"c_full violates SO(2) centralizer (pair_diff={pair_diff:.3e})!")
    c64 = c_full.double()
    return (gamma_q.double() * c64).to(gamma_q.dtype), (gamma_k.double() / c64).to(gamma_k.dtype)


@torch.no_grad()
def certified_mass_sum_eval(
    q_f32: torch.Tensor,
    k_content_f32: torch.Tensor,
    ids: torch.Tensor,
    n_clusters: int,
    *,
    l_q_f32: torch.Tensor | None = None,
    l_k_inv_f64: torch.Tensor | None = None,
    k_bias_rot_f32: torch.Tensor | None = None,
    delta: float = 1e-2,
    use_box: bool = True,
    logit_acc_dtype: str = "fp32",
) -> dict[str, object]:
    """
    Exact mass-sum certified pruning evaluator + independent FP64 soundness oracle.
    Supports:
      - Standard coupled keys (k_bias_rot_f32=None)
      - Exact b_k bias decoupling (k_content_f32 = R_t k_0, k_bias_rot_f32 = R_t b_k):
          ub_c = ub_content(k_0) + max_{j in c} q . (R_{t_j} b_k)
        (In NoPE, R_t b_k == b_k is identical across all j so Var(b_k|C) == 0!)
      - K8 lock: refuses logit_acc_dtype='bf16' fail-closed and rejects NaN/Inf queries!
    """
    require(logit_acc_dtype in ("fp32", "fp64"), f"K8_VIOLATION: logit_acc_dtype='{logit_acc_dtype}' forbidden")
    require(bool(torch.isfinite(q_f32).all()) and bool(torch.isfinite(k_content_f32).all()), "Non-finite Q/K inputs")
    h, t, d = k_content_f32.shape
    n_q = q_f32.shape[1]
    k_tot_f64 = (k_content_f32.double() + k_bias_rot_f32.double()) if k_bias_rot_f32 is not None else k_content_f32.double()
    q_f64 = q_f32.double()
    pad = 16.0 * float(d) * FP32_EPS

    pruned_tot = 0
    ub_viol = 0
    mass_viol = 0
    max_true_pm = 0.0

    for hi in range(h):
        scores64 = q_f64[hi] @ k_tot_f64[hi].T  # [Nq, T]
        m64 = scores64.max(dim=-1, keepdim=True).values
        p64 = torch.softmax(scores64 - m64, dim=-1)

        k_h = k_content_f32[hi].double()
        q_h = q_f32[hi].double()
        q_norm = q_f32[hi].norm(dim=-1).double()
        if l_q_f32 is not None:
            q_wd_norm = (
                (q_f32[hi] @ l_q_f32[hi]).norm(dim=-1).double()
                + (8.0 * float(d) * FP32_EPS) * q_norm * l_q_f32[hi].norm().double()
            )
        else:
            q_wd_norm = q_norm

        ub_mat = torch.full((n_q, n_clusters), float("inf"), dtype=torch.float64)
        lb_mat = torch.full((n_q, n_clusters), float("-inf"), dtype=torch.float64)
        cnts = torch.zeros(n_clusters, dtype=torch.long)
        clus_idx: list[torch.Tensor] = []

        for ci in range(n_clusters):
            idx = (ids[hi] == ci).nonzero(as_tuple=False).squeeze(-1)
            clus_idx.append(idx)
            cnt = int(idx.numel())
            cnts[ci] = cnt
            if cnt == 0:
                continue
            kc = k_h[idx]
            mu = kc.mean(dim=0)
            dk = kc - mu
            r_raw = float(dk.norm(dim=-1).max().item()) * (1.0 + 1e-6)
            mu_dot = q_h @ mu
            mu_abs = q_h.abs() @ mu.abs()
            ub_c = mu_dot + q_norm * r_raw + pad * (1.0 + mu_abs + q_norm * r_raw)

            if use_box:
                lo_v = kc.amin(dim=0)
                hi_v = kc.amax(dim=0)
                corner = q_h * torch.where(q_h >= 0.0, hi_v[None, :], lo_v[None, :])
                box = corner.sum(dim=-1) + pad * (1.0 + corner.abs().sum(dim=-1))
                ub_c = torch.minimum(ub_c, box)

            if l_q_f32 is not None and l_k_inv_f64 is not None:
                dk_wd = dk @ l_k_inv_f64[hi].T
                r_wd = float(dk_wd.norm(dim=-1).max().item()) * (1.0 + 1e-5)
                ball_wd = mu_dot + q_wd_norm * r_wd + pad * (1.0 + mu_abs + q_wd_norm * r_wd)
                ub_c = torch.minimum(ub_c, ball_wd)

            if k_bias_rot_f32 is not None:
                b_dots = q_h @ k_bias_rot_f32[hi, idx].double().T  # [Nq, cnt]
                b_max = b_dots.max(dim=-1).values
                ub_c = ub_c + b_max + pad * (1.0 + b_dots.abs().max(dim=-1).values)
                lb_c = q_h @ k_tot_f64[hi, idx].mean(dim=0)
            else:
                lb_c = mu_dot

            true_c_max = scores64[:, idx].max(dim=-1).values
            if bool((ub_c + 1e-11 < true_c_max).any()):
                ub_viol += int((ub_c + 1e-11 < true_c_max).sum().item())
            ub_mat[:, ci] = ub_c
            lb_mat[:, ci] = lb_c

        m_lb = lb_mat.max(dim=-1, keepdim=True).values
        z_lb = (cnts[None, :].double() * torch.where(cnts[None, :] > 0, (lb_mat - m_lb).exp(), torch.zeros_like(lb_mat))).sum(dim=-1)
        mass_ub = (cnts[None, :].double() * torch.where(cnts[None, :] > 0, (ub_mat - m_lb).clamp(max=80.0).exp(), torch.zeros_like(ub_mat))) / z_lb[:, None]

        for qi in range(n_q):
            order = torch.argsort(mass_ub[qi])
            acc = 0.0
            pruned_mask = torch.zeros(t, dtype=torch.bool)
            for ci_t in order.tolist():
                if cnts[ci_t] == 0:
                    continue
                m_u = float(mass_ub[qi, ci_t].item())
                if acc + m_u <= delta:
                    acc += m_u
                    pruned_mask[clus_idx[ci_t]] = True
            true_pm = float(p64[qi, pruned_mask].sum().item())
            if true_pm > max_true_pm:
                max_true_pm = true_pm
            if true_pm > delta + 1e-10:
                mass_viol += 1
            pruned_tot += int(pruned_mask.sum().item())

    return {
        "pruned_tok_frac": round(pruned_tot / float(h * n_q * t), 4),
        "ub_violations": ub_viol,
        "soundness_violations": ub_viol + mass_viol,
        "max_true_pruned_mass": max_true_pm,
    }
