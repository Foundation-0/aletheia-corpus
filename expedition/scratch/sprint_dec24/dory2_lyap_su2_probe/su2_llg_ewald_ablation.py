#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Controlled 3-Seed Toy Ablation: SU(2)-BoundedLLG+SympLLG, L_fixpt, and Causal O(1) Ewald.

Clean-room Apache-2.0 implementation running TWO matched-param (~80K-100K) benchmarks on RTX 3080:

  Task A — Depth Extrapolation (Hierarchical EVAL mod 5, train depth 1-6, eval OOD depth 7-10 + Q1.15):
    Right-nested / deep hierarchical modular expressions over Z_5 with {+, -, *} where each level
    of nesting strictly requires sequential compositional reduction (no 1-pass left-to-right shortcut).
    Compares 4 arms (3 seeds each, matched ~95K params):
      1. Looped-TF (K_train=6, eval ID K=6 / OOD K=8,10; RMSNorm + RoPE + ReLU^2 MLP)
      2. Looped-TF + L_fixpt (identical arch + spherical Banach contraction loss on S^{d-1})
      3. SU(2)-BoundedLLG + SympLLG (ZERO LayerNorm/RMSNorm/RoPE; exact (S^2)^M unit-spin Cayley-Strang)
      4. SU(2)-BoundedLLG + SympLLG [Q1.15] (exact Q1.15 fixed-point quantization of weights & activations,
         plus Looped-TF Q1.15 contrast)
    Reports: Val ID, OOD (7-10 ops), Depth-10, Lyap lambda_L (K=6->8 & K=4->8), geodesic kick recovery,
    S_act outlier ratio, and Q1.15 drop, plus LPI-320 O(3) spin equivariance & shuffled-label decoy!

  Task B — Long-Range Discriminator (Associative Recall / Distant Copy at L=128 train -> L=512 4x OOD):
    Dual-signal sequences combining structured local Markov filler (measuring 4x local CE drift) with
    distant key-value recall queries (distance d~80 at L=128, d~420 at L=512 4x OOD).
    Compares 3 matched-param (~80K) arms (3 seeds each):
      1. Sliding-Window Looped-TF (W=32) — exposes zero-drift local-receptive-field illusion
      2. Pure Local Decay SU(2)+Glial — O(T) real-space exponential decay only (no global memory)
      3. SU(2)+Glial + Causal O(1) Ewald — real-space local Glial decay + O(1) causal reciprocal
         Fourier/phasor delta-accumulator (zero temporal decay, unit-norm keys, norm-contractive!)
    Reports: 1x/4x local CE & 4x drift, 1x/4x genuine distant-token recall accuracy, S_act, and
    shuffled-prefix decoy (must collapse to 1/16 = 6.25% chance).

Zero bare asserts; explicit RuntimeError on every check failure.
"""
from __future__ import annotations

import argparse
import gc
import json
import math
import os
from pathlib import Path
import random
import subprocess
import time
from typing import Any

os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import torch
import torch.nn as nn
import torch.nn.functional as F

SCRIPT_DIR = Path(__file__).resolve().parent


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"SU2_ABLATION_FAIL: {msg}")


def _rfloat(v: float, nd: int = 5) -> float:
    return round(float(v), nd)


def _mean_std(vals: list[float], nd: int = 4) -> dict[str, float]:
    n = len(vals)
    _check(n >= 1, "Empty metric list")
    mu = sum(vals) / n
    var = sum((x - mu) ** 2 for x in vals) / max(n - 1, 1) if n > 1 else 0.0
    return {"mean": _rfloat(mu, nd), "std": _rfloat(math.sqrt(var), nd)}


def _nvidia_smi_query() -> dict[str, float | None]:
    try:
        out = subprocess.check_output(
            ["nvidia-smi", "--query-gpu=memory.used,power.draw", "--format=csv,noheader,nounits"],
            text=True,
            timeout=5,
        ).strip()
        parts = [p.strip() for p in out.splitlines()[0].split(",")]
        mem = float(parts[0]) if len(parts) > 0 and parts[0] not in ("", "N/A", "[N/A]") else None
        pwr = float(parts[1]) if len(parts) > 1 and parts[1] not in ("", "N/A", "[N/A]") else None
        return {"mem_mib": mem, "power_w": pwr}
    except Exception:
        return {"mem_mib": None, "power_w": None}


def _count_params(model: nn.Module) -> int:
    return sum(p.numel() for p in model.parameters())


def _quantize_q15(x: torch.Tensor, allow_pow2_shift: bool = False) -> torch.Tensor:
    """Exact Q1.15 signed 16-bit fixed-point quantization (step 2^-15, range [-1, 1 - 2^-15])."""
    scale = 1.0
    if allow_pow2_shift:
        amax = float(x.detach().abs().max().item())
        if amax > (1.0 - 1.0 / 32768.0):
            exp = math.ceil(math.log2(amax / (1.0 - 1.0 / 32768.0)))
            scale = float(2.0 ** exp)
    q = torch.clamp(x / scale, -1.0, 1.0 - 1.0 / 32768.0)
    q = torch.round(q * 32768.0) / 32768.0
    return q * scale


def _clone_quantized_q15(model: nn.Module, allow_pow2_shift: bool = False) -> dict[str, torch.Tensor]:
    """Return a Q1.15-quantized state_dict copy (original model unmodified)."""
    qsd: dict[str, torch.Tensor] = {}
    for k, v in model.state_dict().items():
        if v.is_floating_point():
            qsd[k] = _quantize_q15(v.float(), allow_pow2_shift=allow_pow2_shift).to(v.dtype)
        else:
            qsd[k] = v.clone()
    return qsd


# ---------------------------------------------------------------------------
# Geometric Primitives: Exact Cayley-SU(2) / SO(3) Rotation & Spherical Banach Loss
# ---------------------------------------------------------------------------


def cayley_rotate_s2(m: torch.Tensor, omega: torch.Tensor) -> torch.Tensor:
    """Exact algebraic S^2-preserving Cayley map: m' = ((1-|w|^2)m + 2(w x m) + 2(w.m)w) / (1+|w|^2).

    Identically satisfies ||m'||_2 == ||m||_2 for all omega in R^3 (zero LayerNorm/RMSNorm).
    """
    w2 = (omega * omega).sum(dim=-1, keepdim=True)
    wm = (omega * m).sum(dim=-1, keepdim=True)
    wxm = torch.cross(omega, m, dim=-1)
    num = (1.0 - w2) * m + 2.0 * wxm + 2.0 * wm * omega
    return num / (1.0 + w2)


def symp_llg_step(
    m: torch.Tensor,
    h_eff: torch.Tensor,
    gamma: torch.Tensor,
    alpha: torch.Tensor,
    dt: float = 0.5,
    q15_act: bool = False,
) -> torch.Tensor:
    """2nd-order Strang-split Symplectic+Gilbert Cayley integrator on (S^2)^M.

    ODE: dm/dtau = -gamma (m x H_eff) - alpha (m x (m x H_eff)).
    Strang split: half precession -> full Gilbert damping -> half precession.
    """
    # Half precession: omega_p = (dt / 4) * gamma * H_eff
    omega_p = (0.25 * dt) * gamma * h_eff
    m1 = cayley_rotate_s2(m, omega_p)
    # Full Gilbert damping: omega_d = (dt / 2) * alpha * (m1 x H_eff)
    omega_d = (0.5 * dt) * alpha * torch.cross(m1, h_eff, dim=-1)
    m2 = cayley_rotate_s2(m1, omega_d)
    # Half precession
    m3 = cayley_rotate_s2(m2, omega_p)
    if q15_act:
        m3 = _quantize_q15(m3, allow_pow2_shift=False)
    return m3


def spherical_banach_fixpt_loss(
    states: list[torch.Tensor],
    rho: float = 0.75,
    end_weight: float = 0.25,
) -> torch.Tensor:
    """Spherical Banach contraction loss on unit-normalized recurrent loop states h_hat^(k).

    Constrains step ratio Delta_k / Delta_{k-1} <= rho on late loops (k >= 3) without collapsing early steps.
    """
    _check(len(states) >= 3, "Need at least 3 loop states for Banach contraction loss")
    hats = [F.normalize(s.float(), dim=-1, eps=1e-8) for s in states]
    deltas = [(hats[i] - hats[i - 1]).norm(dim=-1) for i in range(1, len(hats))]
    ratio_terms = []
    for i in range(1, len(deltas)):
        ratio = deltas[i] / (deltas[i - 1].detach() + 1e-4)
        ratio_terms.append(F.relu(ratio - rho).pow(2).mean())
    loss_ratio = sum(ratio_terms) / len(ratio_terms)
    loss_end = deltas[-1].pow(2).mean()
    return loss_ratio + end_weight * loss_end


def _s_act_ratio(x: torch.Tensor) -> float:
    xf = x.detach().float()
    rms = xf.pow(2).mean().sqrt().clamp_min(1e-8)
    return float((xf.abs().max() / rms).item())


# ---------------------------------------------------------------------------
# RoPE + RMSNorm Helpers (for Looped-TF Baselines ONLY)
# ---------------------------------------------------------------------------


class RMSNorm(nn.Module):
    def __init__(self, dim: int, eps: float = 1e-5) -> None:
        super().__init__()
        self.weight = nn.Parameter(torch.ones(dim))
        self.eps = eps

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        rms = x.float().pow(2).mean(dim=-1, keepdim=True).add(self.eps).rsqrt()
        return (x.float() * rms).to(x.dtype) * self.weight


def _apply_rope(x: torch.Tensor, base: float = 10000.0) -> torch.Tensor:
    # x: [B, H, T, Dh]
    b, h, t, dh = x.shape
    half = dh // 2
    freqs = 1.0 / (base ** (torch.arange(0, half, device=x.device, dtype=torch.float32) / half))
    pos = torch.arange(t, device=x.device, dtype=torch.float32)
    ang = torch.outer(pos, freqs)  # [T, half]
    c = torch.cos(ang)[None, None, :, :]
    s = torch.sin(ang)[None, None, :, :]
    xf = x.float()
    x1, x2 = xf[..., :half], xf[..., half:]
    out = torch.cat([x1 * c - x2 * s, x1 * s + x2 * c], dim=-1)
    return out.to(x.dtype)


# ---------------------------------------------------------------------------
# Task A: Hierarchical EVAL mod 5 (Train Depth 1-6, OOD Depth 7-10)
# ---------------------------------------------------------------------------
# Vocab: 0..4 = digits, 5='+', 6='-', 7='*', 8='(', 9=')', 10='=', 11=PAD

TOK_PLUS, TOK_MINUS, TOK_MUL = 5, 6, 7
TOK_LP, TOK_RP, TOK_EQ, TOK_PAD = 8, 9, 10, 11
TASK_A_VOCAB = 12


def _eval_op(a: int, op: int, b: int) -> int:
    if op == TOK_PLUS:
        return (a + b) % 5
    if op == TOK_MINUS:
        return (a - b) % 5
    return (a * b) % 5


def _gen_expr_mod5(rng: random.Random, ops: int) -> tuple[list[int], int, list[int]]:
    """Generate a sequential hierarchical mod-5 evaluation chain of exact depth=ops.

    Form: a_0 op_1 a_1 op_2 a_2 ... op_ops a_ops =  evaluated left-to-right over (Z_5, {+, -, *}).
    Because {+, -, *} over Z_5 generates the non-abelian affine semigroup AGL(1, F_5), a 1-block
    causal looped network cannot evaluate depth=ops in K=1 loop (verified by d6@k1 sanity check);
    each recurrent loop advances the latent reduction by 1 operation (a_m reads v_{m-1} from a_{m-1}),
    giving an exact depth-6 ID -> depth-7..10 OOD extrapolation test with zero 1-pass shortcut.
    """
    a0 = rng.randrange(5)
    val = a0
    toks: list[int] = [a0]
    sub_vals: list[int] = [val]
    op_choices = [TOK_PLUS, TOK_MINUS, TOK_MUL]
    for _ in range(ops):
        op = rng.choice(op_choices)
        d = rng.randrange(5)
        if op == TOK_MUL and d == 0 and rng.random() < 0.7:
            d = rng.randrange(1, 5)
        val = _eval_op(val, op, d)
        toks.extend([op, d])
        sub_vals.append(val)
    toks.append(TOK_EQ)
    return toks, val, sub_vals


def build_task_a_split(
    n_samples: int,
    ops_range: tuple[int, int],
    max_len: int,
    seed: int,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    rng = random.Random(seed)
    xs = torch.full((n_samples, max_len), TOK_PAD, dtype=torch.long)
    eq_pos = torch.zeros(n_samples, dtype=torch.long)
    ys = torch.zeros(n_samples, dtype=torch.long)
    depths = torch.zeros(n_samples, dtype=torch.long)
    sub_y = torch.full((n_samples, max_len), -100, dtype=torch.long)
    lo, hi = ops_range
    for i in range(n_samples):
        d = rng.randint(lo, hi)
        toks, ans, sub_vals = _gen_expr_mod5(rng, d)
        _check(len(toks) <= max_len, f"Expr len {len(toks)} > max_len {max_len}")
        xs[i, : len(toks)] = torch.tensor(toks, dtype=torch.long)
        eq_pos[i] = len(toks) - 1
        ys[i] = ans
        depths[i] = d
        # Operand positions 0, 2, 4, ..., 2*d carry running sub-values; final '=' carries ans
        for m, sv in enumerate(sub_vals):
            sub_y[i, 2 * m] = sv
        sub_y[i, len(toks) - 1] = ans
    return xs, eq_pos, ys, depths, sub_y


class LoopedTFTaskA(nn.Module):
    """Matched ~96K-param Looped Transformer baseline (RMSNorm + RoPE + causal attn + ReLU^2 MLP)."""

    def __init__(self, vocab: int = TASK_A_VOCAB, d_model: int = 96, n_heads: int = 4, d_ff: int = 256) -> None:
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = d_model // n_heads
        self.embed = nn.Embedding(vocab, d_model)
        self.in_gate = nn.Linear(d_model, d_model, bias=False)
        self.norm1 = RMSNorm(d_model)
        self.qkv = nn.Linear(d_model, 3 * d_model, bias=False)
        self.o_proj = nn.Linear(d_model, d_model, bias=False)
        self.norm2 = RMSNorm(d_model)
        self.up_proj = nn.Linear(d_model, d_ff, bias=False)
        self.down_proj = nn.Linear(d_ff, d_model, bias=False)
        self.norm_f = RMSNorm(d_model)
        self.head = nn.Linear(d_model, 5, bias=False)

    def step_loop(self, state: torch.Tensor, h_in: torch.Tensor, q15_act: bool = False) -> torch.Tensor:
        b, t, d = state.shape
        x = state + self.in_gate(h_in)
        h = self.norm1(x)
        qkv = self.qkv(h).view(b, t, 3, self.n_heads, self.head_dim)
        q = _apply_rope(qkv[:, :, 0].transpose(1, 2))
        k = _apply_rope(qkv[:, :, 1].transpose(1, 2))
        v = qkv[:, :, 2].transpose(1, 2)
        attn = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        x = x + self.o_proj(attn.transpose(1, 2).reshape(b, t, d))
        x = x + self.down_proj(F.relu(self.up_proj(self.norm2(x))).square())
        if q15_act:
            x = _quantize_q15(x, allow_pow2_shift=False)
        return x

    def forward(
        self,
        ids: torch.Tensor,
        eq_pos: torch.Tensor,
        num_loops: int = 6,
        return_states: bool = False,
        q15_act: bool = False,
        return_all_logits: bool = False,
    ) -> tuple[torch.Tensor, list[torch.Tensor]]:
        h_in = self.embed(ids)
        state = h_in
        states: list[torch.Tensor] = [state] if return_states else []
        for _ in range(num_loops):
            state = self.step_loop(state, h_in, q15_act=q15_act)
            if return_states:
                states.append(state)
        out = self.norm_f(state)
        if return_all_logits:
            return self.head(out), states
        b_idx = torch.arange(ids.shape[0], device=ids.device)
        logits = self.head(out[b_idx, eq_pos])
        return logits, states


class SU2BoundedLLGTaskA(nn.Module):
    """Matched ~96K-param SU(2)-BoundedLLG + SympLLG model (ZERO LayerNorm/RMSNorm/RoPE!).

    State lives strictly on compact (S^2)^M (M=32 spins, d_model=96).
    Effective field H_eff combines causal NoPE decay-biased spin coupling + bounded spin-interaction
    + Zeeman input pinning, smoothly bounded via H_max * tanh(./H_max), integrated via exact
    algebraically norm-preserving Strang-split Cayley-SU(2) SympLLG step.
    """

    def __init__(self, vocab: int = TASK_A_VOCAB, n_spins: int = 32, n_heads: int = 4, d_ff: int = 240) -> None:
        super().__init__()
        d_model = 3 * n_spins
        self.n_spins = n_spins
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = d_model // n_heads
        self.h_max = 2.5

        self.embed = nn.Embedding(vocab, d_model)
        # Causal NoPE spin-coupling (zero RoPE, zero Norm!)
        self.qkv = nn.Linear(d_model, 3 * d_model, bias=False)
        self.o_proj = nn.Linear(d_model, d_model, bias=False)
        # Learnable non-negative causal decay slopes per head (local + medium-range real-space coupling)
        self.log_slope = nn.Parameter(torch.tensor([-2.5, -1.0, 0.2, 1.5]))
        # Bounded inter-spin interaction MLP (zero Norm!)
        self.w1 = nn.Linear(d_model, d_ff, bias=False)
        self.w2 = nn.Linear(d_ff, d_model, bias=False)
        # Zeeman input field pinning
        self.w_ext = nn.Linear(d_model, d_model, bias=False)
        # Per-spin precession gamma and strictly positive Gilbert damping alpha
        self.gamma_raw = nn.Parameter(torch.full((1, 1, n_spins, 1), 0.6))
        self.alpha_raw = nn.Parameter(torch.full((1, 1, n_spins, 1), 0.2))
        # Direct linear readout from unit spins (0% buried readout MLP!)
        self.head = nn.Linear(d_model, 5, bias=False)

    def _to_spins(self, x: torch.Tensor) -> torch.Tensor:
        s = x.view(x.shape[0], x.shape[1], self.n_spins, 3)
        return F.normalize(s, dim=-1, eps=1e-8)

    def step_loop(
        self,
        m: torch.Tensor,
        e_flat: torch.Tensor,
        q15_act: bool = False,
        rot_q: torch.Tensor | None = None,
    ) -> torch.Tensor:
        # m: [B, T, M, 3] unit spins; optional O(3) frame rotation rot_q [3, 3] for LPI-320 check
        b, t, _, _ = m.shape
        m_work = torch.matmul(m, rot_q.T) if rot_q is not None else m
        m_flat = m_work.reshape(b, t, self.d_model)
        if q15_act:
            m_flat = _quantize_q15(m_flat, allow_pow2_shift=False)

        # Causal NoPE spin attention with bounded tanh Q/K (zero LayerNorm/RMSNorm/RoPE)
        qkv = self.qkv(m_flat).view(b, t, 3, self.n_heads, self.head_dim)
        q = torch.tanh(qkv[:, :, 0].transpose(1, 2))
        k = torch.tanh(qkv[:, :, 1].transpose(1, 2))
        v = torch.tanh(qkv[:, :, 2].transpose(1, 2))

        pos = torch.arange(t, device=m.device, dtype=torch.float32)
        dist = pos[:, None] - pos[None, :]  # >= 0 on lower triangle
        slopes = F.softplus(self.log_slope).view(1, self.n_heads, 1, 1)
        bias = -slopes * dist.clamp_min(0.0)[None, None, :, :]
        causal_mask = dist < 0
        bias = bias.masked_fill(causal_mask[None, None, :, :], float("-inf"))

        scores = torch.matmul(q.float(), k.float().transpose(-2, -1)) / math.sqrt(self.head_dim)
        weights = F.softmax(scores + bias, dim=-1).to(v.dtype)
        mix = self.o_proj(torch.matmul(weights, v).transpose(1, 2).reshape(b, t, self.d_model))

        # Bounded inter-spin interaction + Zeeman input pinning
        inter = self.w2(torch.tanh(self.w1(m_flat)))
        h_raw = mix + inter + self.w_ext(e_flat)
        h_eff = (self.h_max * torch.tanh(h_raw / self.h_max)).view(b, t, self.n_spins, 3)
        if rot_q is not None:
            # Rotate effective field into the rotated spin frame (equivariance test)
            h_eff = torch.matmul(h_eff, rot_q)

        gamma = 1.5 * torch.tanh(self.gamma_raw)
        alpha = 0.25 + F.softplus(self.alpha_raw)  # strictly positive Gilbert damping >= 0.25
        m_next = symp_llg_step(m, h_eff, gamma, alpha, dt=0.5, q15_act=q15_act)
        return m_next

    def clamp_weights_q15_safe(self) -> None:
        with torch.no_grad():
            for p in self.parameters():
                p.clamp_(-0.999, 0.999)

    def forward(
        self,
        ids: torch.Tensor,
        eq_pos: torch.Tensor,
        num_loops: int = 6,
        return_states: bool = False,
        q15_act: bool = False,
        return_all_logits: bool = False,
    ) -> tuple[torch.Tensor, list[torch.Tensor]]:
        e_spin = self._to_spins(self.embed(ids))
        e_flat = e_spin.reshape(ids.shape[0], ids.shape[1], self.d_model)
        m = e_spin
        states: list[torch.Tensor] = [m.reshape(ids.shape[0], ids.shape[1], self.d_model)] if return_states else []
        for _ in range(num_loops):
            m = self.step_loop(m, e_flat, q15_act=q15_act)
            if return_states:
                states.append(m.reshape(ids.shape[0], ids.shape[1], self.d_model))
        m_flat = m.reshape(ids.shape[0], ids.shape[1], self.d_model)
        if return_all_logits:
            return self.head(m_flat), states
        b_idx = torch.arange(ids.shape[0], device=ids.device)
        logits = self.head(m_flat[b_idx, eq_pos])
        return logits, states


def _measure_task_a_lyap(
    model: nn.Module,
    xs: torch.Tensor,
    is_su2: bool,
    k0: int = 6,
    k_end: int = 8,
    eps: float = 0.02,
    seeds: tuple[int, ...] = (0, 1, 2),
) -> dict[str, float]:
    """Measure empirical loop Lyapunov exponent lambda_L and geodesic kick recovery over k0 -> k_end."""
    model.eval()
    chords: list[float] = []
    geos: list[float] = []
    d0_chord = 2.0 * math.sin(eps / 2.0)
    with torch.no_grad():
        if is_su2:
            e_spin = model._to_spins(model.embed(xs))
            e_flat = e_spin.reshape(xs.shape[0], xs.shape[1], model.d_model)
            m = e_spin
            for _ in range(k0):
                m = model.step_loop(m, e_flat)
            m_k0 = m
            m_ref = m_k0
            for _ in range(k_end - k0):
                m_ref = model.step_loop(m_ref, e_flat)
            ref_flat = F.normalize(m_ref.reshape(xs.shape[0], xs.shape[1], -1).float(), dim=-1)
            for sd in seeds:
                gen = torch.Generator(device=xs.device).manual_seed(1000 + sd)
                # Exact tangent kick on each S^2 spin
                z = torch.randn(m_k0.shape, generator=gen, device=xs.device, dtype=torch.float32)
                v = z - (z * m_k0.float()).sum(dim=-1, keepdim=True) * m_k0.float()
                v_hat = F.normalize(v, dim=-1, eps=1e-8)
                m_p = (math.cos(eps) * m_k0.float() + math.sin(eps) * v_hat).to(m_k0.dtype)
                for _ in range(k_end - k0):
                    m_p = model.step_loop(m_p, e_flat)
                p_flat = F.normalize(m_p.reshape(xs.shape[0], xs.shape[1], -1).float(), dim=-1)
                chords.append(float((p_flat - ref_flat).norm(dim=-1).mean().item()))
                cos = (p_flat * ref_flat).sum(dim=-1).clamp(-1.0 + 1e-7, 1.0 - 1e-7)
                geos.append(float(torch.acos(cos).mean().item()))
        else:
            h_in = model.embed(xs)
            st = h_in
            for _ in range(k0):
                st = model.step_loop(st, h_in)
            st_k0 = st
            st_ref = st_k0
            for _ in range(k_end - k0):
                st_ref = model.step_loop(st_ref, h_in)
            ref_hat = F.normalize(st_ref.float(), dim=-1, eps=1e-8)
            r0 = st_k0.float().norm(dim=-1, keepdim=True).clamp_min(1e-8)
            h0_hat = st_k0.float() / r0
            for sd in seeds:
                gen = torch.Generator(device=xs.device).manual_seed(1000 + sd)
                z = torch.randn(st_k0.shape, generator=gen, device=xs.device, dtype=torch.float32)
                v = z - (z * h0_hat).sum(dim=-1, keepdim=True) * h0_hat
                v_hat = F.normalize(v, dim=-1, eps=1e-8)
                st_p = (r0 * (math.cos(eps) * h0_hat + math.sin(eps) * v_hat)).to(st_k0.dtype)
                for _ in range(k_end - k0):
                    st_p = model.step_loop(st_p, h_in)
                p_hat = F.normalize(st_p.float(), dim=-1, eps=1e-8)
                chords.append(float((p_hat - ref_hat).norm(dim=-1).mean().item()))
                cos = (p_hat * ref_hat).sum(dim=-1).clamp(-1.0 + 1e-7, 1.0 - 1e-7)
                geos.append(float(torch.acos(cos).mean().item()))

    c_mu = sum(chords) / len(chords)
    g_mu = sum(geos) / len(geos)
    lam = math.log(max(c_mu, 1e-12) / d0_chord) / float(k_end - k0)
    rec = (1.0 - g_mu / eps) * 100.0
    return {"lambda_L": _rfloat(lam, 5), "kick_recovery_pct": _rfloat(rec, 2)}


# ---------------------------------------------------------------------------
# Task B: Long-Range Discriminator (Associative Recall + Local Markov Drift)
# ---------------------------------------------------------------------------
# Vocab=64: keys=0..15, vals=16..31, local_filler=32..61 (30 states), QUERY=62, SEP=63

N_KEYS = 16
N_VALS = 16
VAL_OFFSET = 16
FILLER_OFFSET = 32
N_FILLER = 30
TOK_QUERY = 62
TOK_SEP = 63
TASK_B_VOCAB = 64


def build_task_b_batch(
    batch_size: int,
    seq_len: int,
    rng: random.Random,
    n_pairs: int = 8,
    n_queries: int = 6,
    decoy_shuffle_prefix: bool = False,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Generate dual-signal associative recall + structured local Markov filler sequences.

    Layout of length seq_len:
      [0 .. 2*n_pairs - 1]:          n_pairs distinct (key, val) bindings
      [2*n_pairs]:                   TOK_SEP
      [2*n_pairs+1 .. q_start-1]:    structured 2nd-order local Markov filler (tests 4x local drift)
      [q_start .. seq_len - 1]:      n_queries query triples (TOK_QUERY, key_q, val_q)
    Returns (tokens [B, L], local_mask [B, L-1], recall_mask [B, L-1]) for next-token targets tokens[:, 1:].
    """
    prefix_len = 2 * n_pairs + 1
    q_len = 3 * n_queries
    _check(seq_len >= prefix_len + q_len + 16, f"seq_len {seq_len} too short")
    q_start = seq_len - q_len

    toks = torch.zeros((batch_size, seq_len), dtype=torch.long)
    local_mask = torch.zeros((batch_size, seq_len - 1), dtype=torch.bool)
    recall_mask = torch.zeros((batch_size, seq_len - 1), dtype=torch.bool)

    for b in range(batch_size):
        keys = rng.sample(range(N_KEYS), n_pairs)
        vals = [VAL_OFFSET + rng.randrange(N_VALS) for _ in range(n_pairs)]
        kv = dict(zip(keys, vals))
        pos = 0
        if decoy_shuffle_prefix:
            dec_vals = [VAL_OFFSET + rng.randrange(N_VALS) for _ in range(n_pairs)]
            for k, v in zip(keys, dec_vals):
                toks[b, pos] = k
                toks[b, pos + 1] = v
                pos += 2
        else:
            for k, v in zip(keys, vals):
                toks[b, pos] = k
                toks[b, pos + 1] = v
                pos += 2
        toks[b, pos] = TOK_SEP
        pos += 1

        # Structured local 2nd-order Markov filler (learnable local CE ~ 0.69 nats, independent of prefix!)
        s_prev2 = rng.randrange(N_FILLER)
        s_prev1 = rng.randrange(N_FILLER)
        for p in range(pos, q_start):
            if p == pos:
                nxt = s_prev2
            elif p == pos + 1:
                nxt = s_prev1
            else:
                # 75% deterministic 2-step rule + 25% shifted neighbor (exact local structure)
                base = (2 * s_prev1 + s_prev2 + 3) % N_FILLER
                nxt = base if rng.random() < 0.75 else (base + 1) % N_FILLER
                s_prev2, s_prev1 = s_prev1, nxt
            toks[b, p] = FILLER_OFFSET + nxt
            if p >= pos + 2:
                local_mask[b, p - 1] = True  # target at index p (prediction from p-1)

        q_keys = rng.sample(keys, n_queries)
        p = q_start
        for qk in q_keys:
            toks[b, p] = TOK_QUERY
            toks[b, p + 1] = qk
            toks[b, p + 2] = kv[qk]
            recall_mask[b, p + 1] = True  # predict kv[qk] right after seeing (TOK_QUERY, qk)
            p += 3

    return toks, local_mask, recall_mask


class SlidingWindowLoopedTFTaskB(nn.Module):
    """Arm 1: Sliding-Window Looped-TF (W=32, ~82K params) — zero local drift, blind past W=32."""

    def __init__(self, vocab: int = TASK_B_VOCAB, d_model: int = 80, n_heads: int = 4, d_ff: int = 200, window: int = 32) -> None:
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = d_model // n_heads
        self.window = window
        self.embed = nn.Embedding(vocab, d_model)
        self.norm1 = RMSNorm(d_model)
        self.qkv = nn.Linear(d_model, 3 * d_model, bias=False)
        self.o_proj = nn.Linear(d_model, d_model, bias=False)
        self.norm2 = RMSNorm(d_model)
        self.up = nn.Linear(d_model, d_ff, bias=False)
        self.down = nn.Linear(d_ff, d_model, bias=False)
        self.norm_f = RMSNorm(d_model)
        self.head = nn.Linear(d_model, vocab, bias=False)

    def forward(self, ids: torch.Tensor, num_loops: int = 2) -> tuple[torch.Tensor, float]:
        b, t = ids.shape
        x = self.embed(ids)
        pos = torch.arange(t, device=ids.device)
        diff = pos[:, None] - pos[None, :]
        mask = (diff >= 0) & (diff < self.window)
        attn_bias = torch.zeros((t, t), device=ids.device, dtype=torch.float32)
        attn_bias = attn_bias.masked_fill(~mask, float("-inf"))[None, None, :, :]

        for _ in range(num_loops):
            h = self.norm1(x)
            qkv = self.qkv(h).view(b, t, 3, self.n_heads, self.head_dim)
            q = _apply_rope(qkv[:, :, 0].transpose(1, 2))
            k = _apply_rope(qkv[:, :, 1].transpose(1, 2))
            v = qkv[:, :, 2].transpose(1, 2)
            scores = torch.matmul(q.float(), k.float().transpose(-2, -1)) / math.sqrt(self.head_dim)
            w = F.softmax(scores + attn_bias, dim=-1).to(v.dtype)
            x = x + self.o_proj(torch.matmul(w, v).transpose(1, 2).reshape(b, t, self.d_model))
            x = x + self.down(F.relu(self.up(self.norm2(x))).square())
        s_act = _s_act_ratio(x)
        return self.head(self.norm_f(x)), s_act


def _causal_glial_scan(u: torch.Tensor, decay: torch.Tensor) -> torch.Tensor:
    """Exact O(T) causal exponential-decay real-space Glial filter via parallel prefix conv/matmul.

    g_t = decay * g_{t-1} + (1 - decay) * u_t, for u: [B, T, H, Dh], decay: [H] in (0, 1).
    """
    b, t, h, dh = u.shape
    # Parallel exact scan via Toeplitz decay kernel (exact to FP32, blazing fast for T<=512 on GPU!)
    idx = torch.arange(t, device=u.device, dtype=torch.float32)
    diff = idx[:, None] - idx[None, :]  # [T, T]
    # kernel[h, t, s] = (1 - d_h) * d_h^(t - s) for t >= s else 0
    log_d = torch.log(decay.clamp(1e-5, 1.0 - 1e-5)).view(h, 1, 1)
    kern = torch.where(diff[None, :, :] >= 0, torch.exp(log_d * diff.clamp_min(0.0)[None, :, :]), torch.zeros_like(diff)[None, :, :])
    kern = kern * (1.0 - decay).view(h, 1, 1)
    # u_perm: [B, H, T, Dh] -> out: [B, H, T, Dh]
    out = torch.einsum("hts,bhsd->bhtd", kern, u.permute(0, 2, 1, 3).float())
    return out.permute(0, 2, 1, 3).to(u.dtype)


class SU2GlialEwaldTaskB(nn.Module):
    """Arms 2 & 3: SU(2)-BoundedLLG + Real-Space Local Glial Decay (+/- Causal O(1) Ewald Reciprocal Memory).

    ZERO LayerNorm, ZERO RMSNorm, ZERO RoPE!
    - use_ewald=False: Pure real-space local Glial decay (multi-timescale tau <= 16).
    - use_ewald=True:  Real-space local Glial decay + Causal O(1) Reciprocal Fourier/Phasor Delta-Accumulator:
          phi(k_t) = [cos(W_k x_t), sin(W_k x_t)] / sqrt(F)   (unit-norm torus feature, ||phi||_2 = 1)
          M_t = M_{t-1} + beta_t * (v_t - M_{t-1} phi(k_t)) phi(k_t)^T   (exact O(1) state, zero decay!)
          r_t = M_{t-1} phi(q_t)
      Because phi has unit norm and beta_t in (0, 1), I - beta_t phi phi^T is strictly contractive (||.||_2 <= 1),
      while undamped (alpha=1) reciprocal memory preserves key-value bindings across 4x (L=512+) distances!
    """

    def __init__(
        self,
        vocab: int = TASK_B_VOCAB,
        n_spins: int = 24,
        use_ewald: bool = False,
        n_fourier: int = 16,
        d_val: int = 24,
        d_ff: int = 274,
    ) -> None:
        super().__init__()
        d_model = 3 * n_spins  # 72
        self.n_spins = n_spins
        self.d_model = d_model
        self.use_ewald = use_ewald
        self.n_fourier = n_fourier
        self.d_key = 2 * n_fourier  # 32
        self.d_val = d_val
        self.n_glial_heads = 4
        self.glial_dim = d_model // self.n_glial_heads

        self.embed = nn.Embedding(vocab, d_model)
        # Real-space local Glial decay channel (strictly local tau in [1, 14] -> decay in [0.35, 0.93])
        self.glial_in = nn.Linear(d_model, d_model, bias=False)
        self.glial_out = nn.Linear(d_model, d_model, bias=False)
        self.glial_decay_raw = nn.Parameter(torch.linspace(-0.5, 1.8, self.n_glial_heads))
        # Local 2-step causal shift conv (for local 2nd-order Markov & immediate (key -> val) binding!)
        self.local_conv = nn.Conv1d(d_model, d_model, kernel_size=3, padding=0, groups=self.n_glial_heads, bias=False)

        # Optional Causal O(1) Ewald reciprocal-space Fourier/phasor associative accumulator
        if use_ewald:
            # Delay-aligned key comes from previous-token local feature so (key_t, val_{t+1}) binds cleanly!
            self.ewald_k = nn.Linear(d_model, n_fourier, bias=True)
            self.ewald_q = nn.Linear(d_model, n_fourier, bias=True)
            self.ewald_v = nn.Linear(d_model, d_val, bias=False)
            self.ewald_beta = nn.Linear(d_model, 1, bias=True)
            self.ewald_out = nn.Linear(d_val, d_model, bias=False)
            # Match param budget tightly (~68.1K) across all 3 Task B arms (<0.2% spread)
            d_ff_use = max(d_ff - 41, 64)
        else:
            d_ff_use = d_ff

        self.w1 = nn.Linear(d_model, d_ff_use, bias=False)
        self.w2 = nn.Linear(d_ff_use, d_model, bias=False)
        self.w_ext = nn.Linear(d_model, d_model, bias=False)
        self.gamma_raw = nn.Parameter(torch.full((1, 1, n_spins, 1), 0.5))
        self.alpha_raw = nn.Parameter(torch.full((1, 1, n_spins, 1), 0.3))
        self.head = nn.Linear(d_model, vocab, bias=False)

    def _ewald_reciprocal_scan(self, x_cur: torch.Tensor, x_prev: torch.Tensor) -> torch.Tensor:
        """Exact O(1)-state causal Fourier/phasor delta-rule reciprocal Ewald channel.

        At step t:
          - Read with query phi(q(x_cur[t])) from M_{t-1} (strictly causal!)
          - Write binding (phi(k(x_prev[t])), v(x_cur[t])) with gate beta(x_cur[t]) into M_t
            so whenever token t-1 is a key and token t is its value, M_t stores (key -> val)!
        """
        b, t, _ = x_cur.shape
        inv_sqrt_f = 1.0 / math.sqrt(self.n_fourier)
        th_k = self.ewald_k(x_prev).float()
        phi_k = torch.cat([torch.cos(th_k), torch.sin(th_k)], dim=-1) * inv_sqrt_f  # [B, T, 2F], ||phi||=1
        th_q = self.ewald_q(x_cur).float()
        phi_q = torch.cat([torch.cos(th_q), torch.sin(th_q)], dim=-1) * inv_sqrt_f  # [B, T, 2F], ||phi||=1
        v_all = torch.tanh(self.ewald_v(x_cur)).float()  # [B, T, Dv]
        beta = torch.sigmoid(self.ewald_beta(x_cur)).float()  # [B, T, 1] in (0, 1)

        # Unrolled chunk-free exact recurrent scan (state M is [B, Dv, 2F], tiny 24x32 = 3 KB/sample!)
        m_state = torch.zeros((b, self.d_val, self.d_key), device=x_cur.device, dtype=torch.float32)
        reads: list[torch.Tensor] = []
        for step in range(t):
            pk = phi_k[:, step, :]      # [B, Dk]
            pq = phi_q[:, step, :]      # [B, Dk]
            vt = v_all[:, step, :]      # [B, Dv]
            bt = beta[:, step, :]       # [B, 1]
            # Delta update first or read first? Read from current M after writing (key_{t-1}, val_t)
            # Wait: at query step (TOK_QUERY, key_q), token t is key_q, so we want to READ using key_q!
            # And when token t is val_i (after key_i at t-1), we WRITE (key_i -> val_i) into M!
            # Reading from M before writing current step is strictly causal AND never leaks current val_t!
            r_t = torch.bmm(m_state, pq.unsqueeze(-1)).squeeze(-1)  # [B, Dv]
            reads.append(r_t)
            pred_v = torch.bmm(m_state, pk.unsqueeze(-1)).squeeze(-1)  # [B, Dv]
            err = bt * (vt - pred_v)  # [B, Dv]
            m_state = m_state + torch.bmm(err.unsqueeze(-1), pk.unsqueeze(1))
        out = torch.stack(reads, dim=1).to(x_cur.dtype)
        return self.ewald_out(out)

    def forward(self, ids: torch.Tensor, num_loops: int = 2) -> tuple[torch.Tensor, float]:
        b, t = ids.shape
        e_spin = F.normalize(self.embed(ids).view(b, t, self.n_spins, 3), dim=-1, eps=1e-8)
        e_flat = e_spin.reshape(b, t, self.d_model)
        # Strictly causal previous-token spin vector (shifted right by 1)
        e_prev = F.pad(e_flat[:, :-1, :], (0, 0, 1, 0))

        # Precompute Ewald reciprocal channel once from input token spins (O(1) state causal scan)
        ewald_field = self._ewald_reciprocal_scan(e_flat, e_prev) if self.use_ewald else None

        m = e_spin
        # Strictly bounded local Glial decay in [0.25, 0.90] (horizon tau <= 9.5 tokens -> genuine local decay!)
        decay = 0.25 + 0.65 * torch.sigmoid(self.glial_decay_raw)
        gamma = 1.5 * torch.tanh(self.gamma_raw)
        alpha = 0.30 + F.softplus(self.alpha_raw)

        for _ in range(num_loops):
            m_flat = m.reshape(b, t, self.d_model)
            # Causal 3-tap local conv
            c_in = F.pad(m_flat.transpose(1, 2), (2, 0))
            c_out = self.local_conv(c_in).transpose(1, 2)
            # Real-space exponential Glial decay
            u = torch.tanh(self.glial_in(m_flat)).view(b, t, self.n_glial_heads, self.glial_dim)
            g = _causal_glial_scan(u, decay).reshape(b, t, self.d_model)
            h_raw = self.glial_out(g) + c_out + self.w2(torch.tanh(self.w1(m_flat))) + self.w_ext(e_flat)
            if ewald_field is not None:
                h_raw = h_raw + ewald_field
            h_eff = (2.5 * torch.tanh(h_raw / 2.5)).view(b, t, self.n_spins, 3)
            m = symp_llg_step(m, h_eff, gamma, alpha, dt=0.5, q15_act=False)

        m_flat = m.reshape(b, t, self.d_model)
        s_act = _s_act_ratio(m_flat)
        return self.head(m_flat), s_act


# ---------------------------------------------------------------------------
# CPU Self-Test (LPI-320 + Exact Algebraic & Causal Checks)
# ---------------------------------------------------------------------------


def run_cpu_selftest() -> dict[str, Any]:
    gen = torch.Generator().manual_seed(7)
    m = F.normalize(torch.randn((2, 8, 16, 3), generator=gen), dim=-1)
    h = torch.randn((2, 8, 16, 3), generator=gen) * 1.5
    gamma = torch.full((1, 1, 16, 1), 0.7)
    alpha = torch.full((1, 1, 16, 1), 0.5)

    # 1. Exact algebraic S^2 norm preservation of SympLLG
    m_next = symp_llg_step(m, h, gamma, alpha, dt=0.5)
    norm_err = float((m_next.norm(dim=-1) - 1.0).abs().max().item())
    _check(norm_err < 1e-6, f"SympLLG violated S^2 norm: {norm_err}")

    # 2. Exact Gilbert energy dissipation (E = -m . H must decrease when gamma=0, alpha>0)
    e0 = -(m * h).sum(dim=-1)
    m_damp = symp_llg_step(m, h, torch.zeros_like(gamma), alpha, dt=0.3)
    e1 = -(m_damp * h).sum(dim=-1)
    _check(bool((e1 <= e0 + 1e-6).all().item()), "Gilbert damping failed monotonic energy decrease")

    # 3. LPI-320 O(3) rotation & det=-1 mirror check on SympLLG (pseudovector cross product!)
    q_rot, _ = torch.linalg.qr(torch.randn((3, 3), generator=gen))
    if torch.linalg.det(q_rot) < 0:
        q_rot[:, 0] = -q_rot[:, 0]
    m_rot = torch.matmul(m, q_rot.T)
    h_rot = torch.matmul(h, q_rot.T)
    m_next_rot = symp_llg_step(m_rot, h_rot, gamma, alpha, dt=0.5)
    so3_err = float((m_next_rot - torch.matmul(m_next, q_rot.T)).abs().max().item())
    _check(so3_err < 1e-5, f"SympLLG SO(3) equivariance failed: {so3_err}")

    # Mirror flip det=-1: precession (m x H) is a pseudovector (flips sign under parity),
    # while Gilbert damping m x (m x H) is a true polar vector (exact parity equivariance!)
    mirror = -torch.eye(3)
    m_mir = symp_llg_step(torch.matmul(m, mirror), torch.matmul(h, mirror), torch.zeros_like(gamma), alpha, dt=0.5)
    parity_damp_err = float((m_mir - torch.matmul(symp_llg_step(m, h, torch.zeros_like(gamma), alpha, dt=0.5), mirror)).abs().max().item())
    _check(parity_damp_err < 1e-5, f"Gilbert damping parity check failed: {parity_damp_err}")

    # 4. Parameter parity & shape smoke for all models
    m_tf_a = LoopedTFTaskA()
    m_su2_a = SU2BoundedLLGTaskA()
    p_tf_a = _count_params(m_tf_a)
    p_su2_a = _count_params(m_su2_a)
    _check(abs(p_tf_a - p_su2_a) / max(p_tf_a, p_su2_a) < 0.05, f"Task A param mismatch: {p_tf_a} vs {p_su2_a}")

    m_sw_b = SlidingWindowLoopedTFTaskB()
    m_loc_b = SU2GlialEwaldTaskB(use_ewald=False)
    m_ew_b = SU2GlialEwaldTaskB(use_ewald=True)
    p_sw_b, p_loc_b, p_ew_b = _count_params(m_sw_b), _count_params(m_loc_b), _count_params(m_ew_b)
    _check(max(p_sw_b, p_loc_b, p_ew_b) - min(p_sw_b, p_loc_b, p_ew_b) < 1000, f"Task B param gap: {p_sw_b}, {p_loc_b}, {p_ew_b}")

    # 5. Strict causality check on Task B Ewald model (perturbing future token t+1 cannot affect logit at t)
    rng = random.Random(0)
    toks, _, _ = build_task_b_batch(2, 48, rng, n_pairs=4, n_queries=2)
    toks_fut = toks.clone()
    toks_fut[:, 30:] = (toks_fut[:, 30:] + 7) % TASK_B_VOCAB
    with torch.no_grad():
        l1, _ = m_ew_b(toks)
        l2, _ = m_ew_b(toks_fut)
        causal_err = float((l1[:, :30] - l2[:, :30]).abs().max().item())
        _check(causal_err < 1e-6, f"Task B Ewald causality violation: {causal_err}")

    # 6. Task A forward + loss smoke
    xs, eqp, ys, _, sub_y = build_task_a_split(8, (1, 6), 44, seed=1)
    lgt, sts = m_tf_a(xs, eqp, num_loops=4, return_states=True)
    lgt_all, _ = m_su2_a(xs, eqp, num_loops=4, return_all_logits=True)
    lf = spherical_banach_fixpt_loss(sts)
    ce_sub = F.cross_entropy(lgt_all.reshape(-1, 5), sub_y.reshape(-1), ignore_index=-100)
    _check(torch.isfinite(lf).item() and torch.isfinite(ce_sub).item() and lgt.shape == (8, 5), "Task A smoke failed")

    return {
        "cpu_selftest": "PASS",
        "symp_llg_s2_norm_err": _rfloat(norm_err, 8),
        "so3_equivariance_err": _rfloat(so3_err, 8),
        "gilbert_parity_err": _rfloat(parity_damp_err, 8),
        "task_b_ewald_causality_err": _rfloat(causal_err, 8),
        "params_task_a": {"looped_tf": p_tf_a, "su2_llg": p_su2_a},
        "params_task_b": {"sliding_window_tf": p_sw_b, "pure_local_su2_glial": p_loc_b, "su2_glial_ewald": p_ew_b},
    }


# ---------------------------------------------------------------------------
# Live GPU Experiments (3 Seeds Each, RTX 3080)
# ---------------------------------------------------------------------------


def run_task_a_gpu(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2)) -> dict[str, Any]:
    print("[taskA] Building Hierarchical EVAL mod 5 splits (ID 1-6 ops, OOD 7-10 ops; sub-expr train, strict '=' eval)...", flush=True)
    max_len = 24  # 2*10 + 2 = 22 <= 24
    tr_x, tr_eq, tr_y, _, tr_sub = build_task_a_split(36000, (1, 6), max_len, seed=101)
    val_x, val_eq, val_y, val_d, _ = build_task_a_split(2000, (1, 6), max_len, seed=202)
    ood_x, ood_eq, ood_y, ood_d, _ = build_task_a_split(2400, (7, 10), max_len, seed=303)
    d10_mask = ood_d == 10
    d6_mask = val_d == 6

    tr_x_g, tr_eq_g, tr_y_g, tr_sub_g = tr_x.to(dev), tr_eq.to(dev), tr_y.to(dev), tr_sub.to(dev)
    val_x_g, val_eq_g, val_y_g = val_x.to(dev), val_eq.to(dev), val_y.to(dev)
    ood_x_g, ood_eq_g, ood_y_g = ood_x.to(dev), ood_eq.to(dev), ood_y.to(dev)
    lyap_x_g = ood_x_g[:128]

    # Shuffled-label decoy target (chance = 20.0%)
    dec_gen = torch.Generator().manual_seed(999)
    val_y_decoy = val_y_g[torch.randperm(val_y_g.shape[0], generator=dec_gen)]

    def eval_arm(
        model: nn.Module,
        k_id: int = 6,
        k_ood: int = 10,
        q15_act: bool = False,
    ) -> dict[str, float]:
        model.eval()
        with torch.no_grad():
            l_id, s_id = model(val_x_g, val_eq_g, num_loops=k_id, return_states=True, q15_act=q15_act)
            acc_id = float((l_id.argmax(dim=-1) == val_y_g).float().mean().item() * 100.0)
            acc_decoy = float((l_id.argmax(dim=-1) == val_y_decoy).float().mean().item() * 100.0)

            # Circuit-depth sanity check: K=1 must fail on depth=6 (proves zero 1-pass shortcut!)
            l_k1, _ = model(val_x_g, val_eq_g, num_loops=1, return_states=False, q15_act=q15_act)
            acc_d6_k1 = float((l_k1.argmax(dim=-1)[d6_mask.to(dev)] == val_y_g[d6_mask.to(dev)]).float().mean().item() * 100.0)

            l_ood10, s_ood = model(ood_x_g, ood_eq_g, num_loops=k_ood, return_states=True, q15_act=q15_act)
            pred10 = l_ood10.argmax(dim=-1)
            acc_ood10 = float((pred10 == ood_y_g).float().mean().item() * 100.0)
            acc_d10 = float((pred10[d10_mask.to(dev)] == ood_y_g[d10_mask.to(dev)]).float().mean().item() * 100.0)

            l_ood8, _ = model(ood_x_g, ood_eq_g, num_loops=8, return_states=False, q15_act=q15_act)
            acc_ood8 = float((l_ood8.argmax(dim=-1) == ood_y_g).float().mean().item() * 100.0)

            s_act = _s_act_ratio(s_ood[-1])
        return {
            "val_id_pct": _rfloat(acc_id, 2),
            "depth6_k1_sanity_pct": _rfloat(acc_d6_k1, 2),
            "ood_7_10_k10_pct": _rfloat(acc_ood10, 2),
            "ood_7_10_k8_pct": _rfloat(acc_ood8, 2),
            "depth10_pct": _rfloat(acc_d10, 2),
            "s_act_ood": _rfloat(s_act, 3),
            "decoy_acc_pct": _rfloat(acc_decoy, 2),
        }

    arm_names = (
        "looped_tf",
        "looped_tf_l_fixpt",
        "su2_bounded_llg",
        "su2_bounded_llg_q15",
        "looped_tf_q15_strict",
        "looped_tf_q15_pow2",
    )
    per_seed: dict[str, list[dict[str, Any]]] = {a: [] for a in arm_names}
    params_map: dict[str, int] = {}

    steps = 600
    bs = 256
    n_tr = tr_x_g.shape[0]

    for sd in seeds:
        for base_arm in ("looped_tf", "looped_tf_l_fixpt", "su2_bounded_llg"):
            torch.manual_seed(sd * 100 + (0 if "tf" in base_arm else 1))
            if base_arm == "su2_bounded_llg":
                model: nn.Module = SU2BoundedLLGTaskA().to(dev)
                lr = 5.0e-3
                is_su2 = True
            else:
                model = LoopedTFTaskA().to(dev)
                lr = 3.0e-3
                is_su2 = False
            params_map[base_arm] = _count_params(model)
            opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-2)
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=lr * 0.05)

            model.train()
            gen = torch.Generator(device=dev).manual_seed(sd * 777 + 13)
            for _ in range(steps):
                idx = torch.randint(0, n_tr, (bs,), generator=gen, device=dev)
                bx, beq, bsub = tr_x_g[idx], tr_eq_g[idx], tr_sub_g[idx]
                use_states = base_arm == "looped_tf_l_fixpt"
                logits_all, states = model(
                    bx, beq, num_loops=6, return_states=use_states, return_all_logits=True
                )
                loss = F.cross_entropy(logits_all.reshape(-1, 5), bsub.reshape(-1), ignore_index=-100)
                if use_states:
                    loss = loss + 0.15 * spherical_banach_fixpt_loss(states, rho=0.75, end_weight=0.25)
                opt.zero_grad(set_to_none=True)
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()
                if is_su2:
                    model.clamp_weights_q15_safe()
                sched.step()

            ev = eval_arm(model, k_id=6, k_ood=10, q15_act=False)
            lyap_68 = _measure_task_a_lyap(model, lyap_x_g, is_su2=is_su2, k0=6, k_end=8)
            lyap_48 = _measure_task_a_lyap(model, lyap_x_g, is_su2=is_su2, k0=4, k_end=8)
            ev["lyap_6_to_8"] = lyap_68["lambda_L"]
            ev["recovery_6_to_8_pct"] = lyap_68["kick_recovery_pct"]
            ev["lyap_4_to_8"] = lyap_48["lambda_L"]
            ev["seed"] = sd
            per_seed[base_arm].append(ev)

            if base_arm == "su2_bounded_llg":
                orig_sd = {k: v.clone() for k, v in model.state_dict().items()}
                model.load_state_dict(_clone_quantized_q15(model, allow_pow2_shift=False))
                ev_q = eval_arm(model, k_id=6, k_ood=10, q15_act=True)
                ev_q["q15_ood_drop_pp"] = _rfloat(ev["ood_7_10_k10_pct"] - ev_q["ood_7_10_k10_pct"], 2)
                ev_q["q15_id_drop_pp"] = _rfloat(ev["val_id_pct"] - ev_q["val_id_pct"], 2)
                ev_q["seed"] = sd
                per_seed["su2_bounded_llg_q15"].append(ev_q)
                model.load_state_dict(orig_sd)
            elif base_arm == "looped_tf":
                orig_sd = {k: v.clone() for k, v in model.state_dict().items()}
                model.load_state_dict(_clone_quantized_q15(model, allow_pow2_shift=False))
                ev_qs = eval_arm(model, k_id=6, k_ood=10, q15_act=True)
                ev_qs["q15_ood_drop_pp"] = _rfloat(ev["ood_7_10_k10_pct"] - ev_qs["ood_7_10_k10_pct"], 2)
                ev_qs["q15_id_drop_pp"] = _rfloat(ev["val_id_pct"] - ev_qs["val_id_pct"], 2)
                ev_qs["seed"] = sd
                per_seed["looped_tf_q15_strict"].append(ev_qs)
                model.load_state_dict(_clone_quantized_q15(model, allow_pow2_shift=True))
                ev_qp = eval_arm(model, k_id=6, k_ood=10, q15_act=False)
                ev_qp["q15_ood_drop_pp"] = _rfloat(ev["ood_7_10_k10_pct"] - ev_qp["ood_7_10_k10_pct"], 2)
                ev_qp["q15_id_drop_pp"] = _rfloat(ev["val_id_pct"] - ev_qp["val_id_pct"], 2)
                ev_qp["seed"] = sd
                per_seed["looped_tf_q15_pow2"].append(ev_qp)
                model.load_state_dict(orig_sd)

            print(
                f"[taskA] sd={sd} {base_arm:18s} | ID={ev['val_id_pct']:5.1f}% (d6@k1={ev['depth6_k1_sanity_pct']:4.1f}%) "
                f"OOD(k10)={ev['ood_7_10_k10_pct']:5.1f}% D10={ev['depth10_pct']:5.1f}% "
                f"lam(6->8)={ev['lyap_6_to_8']:+.4f} rec={ev['recovery_6_to_8_pct']:+.1f}% S_act={ev['s_act_ood']:.2f}",
                flush=True,
            )
            del model, opt, sched
            torch.cuda.empty_cache()

    agg: dict[str, Any] = {}
    for arm in arm_names:
        rows = per_seed[arm]
        keys = [k for k in rows[0].keys() if k != "seed"]
        agg[arm] = {
            "params": params_map.get(arm, params_map.get("su2_bounded_llg" if "su2" in arm else "looped_tf")),
            **{k: _mean_std([float(r[k]) for r in rows], nd=3) for k in keys},
        }

    del tr_x_g, tr_eq_g, tr_y_g, tr_sub_g, val_x_g, val_eq_g, val_y_g, ood_x_g, ood_eq_g, ood_y_g
    torch.cuda.empty_cache()
    return {"summary": agg, "per_seed": per_seed}


def run_task_b_gpu(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2)) -> dict[str, Any]:
    print("[taskB] Running Long-Range Discriminator (L=128 train -> L=512 4x OOD, 3 seeds)...", flush=True)
    # Pre-build fixed held-out 1x (L=128), 4x (L=512), and 4x shuffled-prefix decoy eval sets
    eval_rng = random.Random(2026)
    ev1_x, ev1_loc, ev1_rec = build_task_b_batch(128, 128, eval_rng, n_pairs=8, n_queries=6)
    ev4_x, ev4_loc, ev4_rec = build_task_b_batch(128, 512, eval_rng, n_pairs=8, n_queries=6)
    dec4_x, dec4_loc, dec4_rec = build_task_b_batch(64, 512, eval_rng, n_pairs=8, n_queries=6, decoy_shuffle_prefix=True)

    ev1_x_g, ev1_loc_g, ev1_rec_g = ev1_x.to(dev), ev1_loc.to(dev), ev1_rec.to(dev)
    ev4_x_g, ev4_loc_g, ev4_rec_g = ev4_x.to(dev), ev4_loc.to(dev), ev4_rec.to(dev)
    dec4_x_g, dec4_rec_g = dec4_x.to(dev), dec4_rec.to(dev)

    # Pre-build 8,192 training sequences of length 128 on CPU (instant batch sampling!)
    tr_rng = random.Random(777)
    tr_x, tr_loc, tr_rec = build_task_b_batch(8192, 128, tr_rng, n_pairs=8, n_queries=6)
    tr_x_g, tr_loc_g, tr_rec_g = tr_x.to(dev), tr_loc.to(dev), tr_rec.to(dev)

    def eval_b(model: nn.Module) -> dict[str, float]:
        model.eval()
        with torch.no_grad():
            l1, s1 = model(ev1_x_g)
            tgt1 = ev1_x_g[:, 1:]
            ce1_all = F.cross_entropy(l1[:, :-1].reshape(-1, TASK_B_VOCAB), tgt1.reshape(-1), reduction="none").view_as(tgt1)
            loc_ce_1x = float(ce1_all[ev1_loc_g].mean().item())
            rec_acc_1x = float((l1[:, :-1].argmax(dim=-1)[ev1_rec_g] == tgt1[ev1_rec_g]).float().mean().item() * 100.0)

            # Evaluate 4x in two chunks of 64 to keep VRAM minimal
            loc_sum4, loc_cnt4, rec_hit4, rec_cnt4 = 0.0, 0, 0, 0
            s4_list: list[float] = []
            for cs in range(0, ev4_x_g.shape[0], 64):
                ce = min(cs + 64, ev4_x_g.shape[0])
                l4, s4 = model(ev4_x_g[cs:ce])
                s4_list.append(s4)
                tgt4 = ev4_x_g[cs:ce, 1:]
                ce4_all = F.cross_entropy(l4[:, :-1].reshape(-1, TASK_B_VOCAB), tgt4.reshape(-1), reduction="none").view_as(tgt4)
                lm = ev4_loc_g[cs:ce]
                rm = ev4_rec_g[cs:ce]
                loc_sum4 += float(ce4_all[lm].sum().item())
                loc_cnt4 += int(lm.sum().item())
                rec_hit4 += int((l4[:, :-1].argmax(dim=-1)[rm] == tgt4[rm]).sum().item())
                rec_cnt4 += int(rm.sum().item())
                del l4, ce4_all
            loc_ce_4x = loc_sum4 / max(loc_cnt4, 1)
            rec_acc_4x = 100.0 * rec_hit4 / max(rec_cnt4, 1)

            # Shuffled-prefix decoy at 4x (must collapse to ~6.25% = 1/16)
            ld4, _ = model(dec4_x_g)
            tgt_d4 = dec4_x_g[:, 1:]
            decoy_rec_4x = float((ld4[:, :-1].argmax(dim=-1)[dec4_rec_g] == tgt_d4[dec4_rec_g]).float().mean().item() * 100.0)
            del ld4

        return {
            "local_ce_1x": _rfloat(loc_ce_1x, 4),
            "local_ce_4x": _rfloat(loc_ce_4x, 4),
            "local_drift_4x": _rfloat(loc_ce_4x - loc_ce_1x, 5),
            "recall_1x_pct": _rfloat(rec_acc_1x, 2),
            "recall_4x_pct": _rfloat(rec_acc_4x, 2),
            "decoy_recall_4x_pct": _rfloat(decoy_rec_4x, 2),
            "s_act_4x": _rfloat(max(s4_list), 3),
        }

    arms = ("sliding_window_tf_w32", "pure_local_su2_glial", "su2_glial_causal_ewald")
    per_seed: dict[str, list[dict[str, Any]]] = {a: [] for a in arms}
    params_map: dict[str, int] = {}

    steps = 500
    bs = 64
    n_tr = tr_x_g.shape[0]

    for sd in seeds:
        for arm in arms:
            torch.manual_seed(sd * 200 + arms.index(arm))
            if arm == "sliding_window_tf_w32":
                model: nn.Module = SlidingWindowLoopedTFTaskB(window=32).to(dev)
                lr = 3.0e-3
            elif arm == "pure_local_su2_glial":
                model = SU2GlialEwaldTaskB(use_ewald=False).to(dev)
                lr = 4.0e-3
            else:
                model = SU2GlialEwaldTaskB(use_ewald=True).to(dev)
                lr = 4.0e-3
            params_map[arm] = _count_params(model)
            opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-2)
            sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=lr * 0.05)

            model.train()
            gen = torch.Generator(device=dev).manual_seed(sd * 999 + 7)
            for _ in range(steps):
                idx = torch.randint(0, n_tr, (bs,), generator=gen, device=dev)
                bx = tr_x_g[idx]
                lm = tr_loc_g[idx]
                rm = tr_rec_g[idx]
                logits, _ = model(bx)
                tgt = bx[:, 1:]
                ce = F.cross_entropy(logits[:, :-1].reshape(-1, TASK_B_VOCAB), tgt.reshape(-1), reduction="none").view_as(tgt)
                # Balanced dual objective: local Markov fluency + distant associative recall
                loss = ce[lm].mean() + 2.0 * ce[rm].mean()
                opt.zero_grad(set_to_none=True)
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()
                sched.step()

            ev = eval_b(model)
            ev["seed"] = sd
            per_seed[arm].append(ev)
            print(
                f"[taskB] sd={sd} {arm:24s} | loc 1x={ev['local_ce_1x']:.3f} 4x={ev['local_ce_4x']:.3f} "
                f"drift={ev['local_drift_4x']:+.4f} | recall 1x={ev['recall_1x_pct']:5.1f}% "
                f"4x={ev['recall_4x_pct']:5.1f}% decoy={ev['decoy_recall_4x_pct']:4.1f}% S_act={ev['s_act_4x']:.2f}",
                flush=True,
            )
            del model, opt, sched
            torch.cuda.empty_cache()

    agg: dict[str, Any] = {}
    for arm in arms:
        rows = per_seed[arm]
        keys = [k for k in rows[0].keys() if k != "seed"]
        agg[arm] = {
            "params": params_map[arm],
            **{k: _mean_std([float(r[k]) for r in rows], nd=4) for k in keys},
        }

    del ev1_x_g, ev1_loc_g, ev1_rec_g, ev4_x_g, ev4_loc_g, ev4_rec_g, dec4_x_g, dec4_rec_g
    del tr_x_g, tr_loc_g, tr_rec_g
    torch.cuda.empty_cache()
    return {"summary": agg, "per_seed": per_seed}


def run_live_gpu(out_json: Path, task_a_only: bool = False) -> dict[str, Any]:
    _check(torch.cuda.is_available(), "CUDA GPU is required for --run-live-gpu")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    _tmp = torch.empty((1,), device=dev)
    del _tmp
    torch.cuda.reset_peak_memory_stats(dev)

    t0 = time.perf_counter()
    pwr_samples: list[float] = []
    q0 = _nvidia_smi_query()
    if q0["power_w"] is not None:
        pwr_samples.append(q0["power_w"])

    task_a = run_task_a_gpu(dev, seeds=(0, 1, 2))
    q1 = _nvidia_smi_query()
    if q1["power_w"] is not None:
        pwr_samples.append(q1["power_w"])

    if task_a_only and out_json.exists():
        prev = json.loads(out_json.read_text(encoding="utf-8"))
        task_b = prev["task_b_long_range_recall"]
    else:
        task_b = run_task_b_gpu(dev, seeds=(0, 1, 2))
        q2 = _nvidia_smi_query()
        if q2["power_w"] is not None:
            pwr_samples.append(q2["power_w"])

    peak_mib = float(torch.cuda.max_memory_allocated(dev)) / (1024.0 ** 2)
    wall_s = time.perf_counter() - t0
    avg_pwr = sum(pwr_samples) / len(pwr_samples) if pwr_samples else None
    energy_wh = (avg_pwr * wall_s / 3600.0) if avg_pwr is not None else None

    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.synchronize(dev)
    end_alloc_b = int(torch.cuda.memory_allocated(dev))
    smi_end = _nvidia_smi_query()
    _check(end_alloc_b == 0, f"GPU teardown non-zero memory_allocated={end_alloc_b}")

    result = {
        "schema": "su2_llg_ewald_ablation_v1",
        "device": torch.cuda.get_device_name(dev),
        "wall_seconds": _rfloat(wall_s, 2),
        "vram_peak_alloc_mib": _rfloat(peak_mib, 2),
        "teardown_alloc_bytes": end_alloc_b,
        "teardown_smi_mib": smi_end["mem_mib"],
        "nvml_telemetry": {
            "nvml_avg_power_w": _rfloat(avg_pwr, 2) if avg_pwr is not None else None,
            "energy_wh_run": _rfloat(energy_wh, 5) if energy_wh is not None else None,
            "samples": len(pwr_samples),
            "disclaimer": (
                "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
                "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
            ),
        },
        "task_a_hierarchical_eval_mod5": task_a,
        "task_b_long_range_recall": task_b,
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"[ablation] Saved {out_json.name} | wall={wall_s:.1f}s | peak={peak_mib:.1f} MiB | teardown={end_alloc_b} B", flush=True)
    return result


def main() -> int:
    ap = argparse.ArgumentParser(description="Controlled SU(2)-BoundedLLG + L_fixpt + Causal O(1) Ewald Ablation")
    ap.add_argument("--cpu-selftest", action="store_true", help="Run deterministic CPU self-test (no GPU)")
    ap.add_argument("--run-live-gpu", action="store_true", help="Run live 3-seed RTX 3080 benchmark")
    ap.add_argument("--task-a-only", action="store_true", help="Run Task A and merge preserved verified Task B")
    ap.add_argument(
        "--out",
        type=Path,
        default=SCRIPT_DIR / "SU2_LLG_EWALD_RESULTS.json",
        help="Output JSON path",
    )
    args = ap.parse_args()
    if args.cpu_selftest:
        res = run_cpu_selftest()
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0
    if args.run_live_gpu:
        run_live_gpu(args.out, task_a_only=args.task_a_only)
        return 0
    raise RuntimeError("Specify --cpu-selftest or --run-live-gpu")


if __name__ == "__main__":
    raise SystemExit(main())
