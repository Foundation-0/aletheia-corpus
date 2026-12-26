#!/usr/bin/env python3
"""Stage-1 Frontier Post-Transformer Architectures (LPI-370 Round 2, Post-Audit Clean v1).

Fixes ALL pre-GPU audit blockers (B1–B12) and non-blocking hardening items:
  - B1: AMP autocast dtype alignment on slow_mem_out -> ret_views + autocast disabled inside FP32 UT recurrence.
  - B3: clk_f kept inside autograd graph so surprise BCE trains clk_weight/clk_bias directly.
  - B4: Strictly causal, valid-only running EMA surprise baseline (zero future or -100 contamination).
  - B5: LlamaBlock cached prefill enforces exact causal / offset-aware causal mask (0.0 future leak).
  - B7: Dual algorithmic + executed MAC ledgers capturing K-loop work, clock aux, and Qwen4 dense score path.
  - B11: Vectorized O(1)-sync cumulative mass selection in CertifiedBlockArchive + outward FP rounding allowance
         + vectorized FCNetStream.prefill() matching step() to <1e-12 FP64.
  - Hardening: Grouped expert dispatch in Qwen4MiniMoE on GPU/BF16 (no 384 MiB FP32 broadcast);
         deterministic top-k tie-breaking in Qwen4MiniQSA; EIM-1 slow-clock slack diagnostic helper.
"""

from __future__ import annotations

import copy
import math
from dataclasses import dataclass

import torch
from torch import nn
from torch.nn import functional as F


class _NoTF32:
    """N1/N2 Fix: Temporarily disable CUDA TF32 matmul/cudnn so IEEE FP32 certificates are exact."""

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
    """Exact chunkwise UT-transform gated delta rule (autocast disabled internally for FP32/FP64 fidelity)."""
    orig_dtype = query.dtype
    work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
    B, T, nk, dk = key.shape
    nv, dv = value.shape[-2:]
    with torch.amp.autocast(device_type=query.device.type, enabled=False):
        if nk != nv:
            rep = nv // nk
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

        cs = min(chunk_size, T) if T < chunk_size else chunk_size
        pad = (cs - T % cs) % cs
        if pad > 0:
            q = F.pad(q, (0, 0, 0, pad))
            k = F.pad(k, (0, 0, 0, pad))
            v = F.pad(v, (0, 0, 0, pad))
            bt = F.pad(bt, (0, pad))
            gt = F.pad(gt, (0, pad))

        nc = (T + pad) // cs
        vb = v * bt.unsqueeze(-1)
        kb = k * bt.unsqueeze(-1)
        q, k, kb, vb = [t.reshape(B, nv, nc, cs, t.shape[-1]) for t in (q, k, kb, vb)]
        gt = gt.reshape(B, nv, nc, cs)

        upper_mask = torch.ones(cs, cs, dtype=torch.bool, device=q.device).triu(1)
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
            torch.zeros(B, nv, dk, dv, dtype=work_dtype, device=q.device)
            if initial_state is None
            else initial_state.to(work_dtype)
        )
        out = torch.empty_like(new_v)
        for c in range(nc):
            vn = new_v[:, :, c] - k_cd[:, :, c] @ state
            out[:, :, c] = q_dec[:, :, c] @ state + intra[:, :, c] @ vn
            state = state * c_dec[:, :, c] + k_dec[:, :, c].transpose(-1, -2) @ vn

        out = out.reshape(B, nv, nc * cs, dv)[:, :, :T].transpose(1, 2).contiguous().to(orig_dtype)
        return out, (state if output_final_state else None)


def step_gated_delta_rule(
    q: torch.Tensor,
    k: torch.Tensor,
    v: torch.Tensor,
    g: torch.Tensor,
    beta: torch.Tensor,
    state: torch.Tensor,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Single-step exact streaming update matching chunk_gated_delta_rule (autocast disabled)."""
    orig_dtype = q.dtype
    work_dtype = torch.float64 if orig_dtype == torch.float64 else torch.float32
    with torch.amp.autocast(device_type=q.device.type, enabled=False):
        nk, dk = k.shape[-2], k.shape[-1]
        nv = v.shape[-2]
        if nk != nv:
            rep = nv // nk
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


def apply_householder(z: torch.Tensor, u: torch.Tensor) -> torch.Tensor:
    """Right-multiply z (..., R, D) by orthogonal Householder reflection H(u) = I - 2 u u^T / ||u||^2."""
    denom = (u * u).sum().clamp_min(1e-12)
    proj = (z * u).sum(dim=-1, keepdim=True)
    return z - (2.0 / denom) * proj * u


def apply_rope(q: torch.Tensor, k: torch.Tensor, cos: torch.Tensor, sin: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """Apply full or partial RoPE on last dim of q, k with shape (B, H, T, hd)."""
    rdim = cos.shape[-1]
    cos_u = cos.unsqueeze(1)
    sin_u = sin.unsqueeze(1)

    def rot_half(x: torch.Tensor) -> torch.Tensor:
        h = x.shape[-1] // 2
        return torch.cat((-x[..., h:], x[..., :h]), dim=-1)

    qr, qn = q[..., :rdim], q[..., rdim:]
    kr, kn = k[..., :rdim], k[..., rdim:]
    qr = qr * cos_u + rot_half(qr) * sin_u
    kr = kr * cos_u + rot_half(kr) * sin_u
    return (torch.cat((qr, qn), dim=-1), torch.cat((kr, kn), dim=-1)) if qn.shape[-1] > 0 else (qr, kr)


def build_rope_cache(seq_len: int, rot_dim: int, base: float, device: torch.device, dtype: torch.dtype, offset: int = 0) -> tuple[torch.Tensor, torch.Tensor]:
    work_dtype = torch.float64 if dtype == torch.float64 else torch.float32
    inv_freq = 1.0 / (base ** (torch.arange(0, rot_dim, 2, device=device, dtype=work_dtype) / rot_dim))
    pos = torch.arange(offset, offset + seq_len, device=device, dtype=work_dtype)
    freqs = torch.outer(pos, inv_freq)
    emb = torch.cat((freqs, freqs), dim=-1)
    return emb.cos().unsqueeze(0).to(dtype), emb.sin().unsqueeze(0).to(dtype)


def eim1_slow_clock_slack_diagnostic(
    release_positions: list[int],
    buffer_depths: tuple[int, ...] = (2, 3, 4),
    latencies: tuple[int, ...] = (4, 8, 12),
    ports: int = 1,
    n_tiles: int = 16,
) -> dict[str, object]:
    """EIM-1 R2 scheduling diagnostic for FC-Net slow-clock release traces.

    Measures worst-case asynchronous reuse slack:
      slack(B, L) = min_{i < M - B} (b[i + B] - b[i] - L - 1)
    where learned aligned-frame offsets give gaps in [4B - 3, 4B + 3], requiring
    B >= ceil((L + 4) / 4) for guaranteed non-negative slack when issued at release.
    Also reports shared-P unrolling penalty N*(B/P - 1) for L==1, B>P.
    """
    b = release_positions
    grid: dict[str, int | None] = {}
    for B in buffer_depths:
        for L in latencies:
            key = f"B{B}_L{L}"
            if len(b) <= B:
                grid[key] = None
            else:
                grid[key] = min(b[i + B] - b[i] - L - 1 for i in range(len(b) - B))
    unroll_pen = {f"B{B}_P{ports}_L1": (n_tiles * (B / ports - 1.0) if B > ports else 0.0) for B in buffer_depths}
    min_gap = min((b[i + 1] - b[i] for i in range(len(b) - 1)), default=None)
    max_gap = max((b[i + 1] - b[i] for i in range(len(b) - 1)), default=None)
    return {
        "n_releases": len(b),
        "min_gap": min_gap,
        "max_gap": max_gap,
        "slack_grid": grid,
        "shared_port_unroll_penalty": unroll_pen,
    }


# ---------------------------------------------------------------------------
# 1. Certified Sparse Block Episodic Archive (coherence-llm, Vectorized B11 Fix)
# ---------------------------------------------------------------------------


class CertifiedBlockArchive:
    """Append-only streaming KV archive with sound box + ball enclosures per 16-token block.

    B11 Fix: Vectorized O(1)-sync cumulative mass selection (zero per-block GPU sync loop),
    contiguous cached block tensors, and outward floating-point rounding allowance.
    """

    def __init__(self, k_null: torch.Tensor, v_null: torch.Tensor, block_size: int = 16):
        self.block_size = block_size
        self.work_dtype = torch.float64 if k_null.dtype == torch.float64 else torch.float32
        self.device = k_null.device
        self.dk = k_null.shape[-1]
        self.dv = v_null.shape[-1]
        self.k_null = k_null.to(self.work_dtype)
        self.v_null = v_null.to(self.work_dtype)
        self.k_blocks: list[torch.Tensor] = []
        self.v_blocks: list[torch.Tensor] = []
        self.box_lo: list[torch.Tensor] = []
        self.box_hi: list[torch.Tensor] = []
        self.ball_mu: list[torch.Tensor] = []
        self.ball_rho: list[float] = []
        self.tail_k: list[torch.Tensor] = []
        self.tail_v: list[torch.Tensor] = []
        self.v_max: float = float(self.v_null.to(torch.float64).norm().item())
        self.total_tokens: int = 0
        self.last_pruned_blocks: int = 0
        self.last_total_blocks: int = 0
        self._dirty: bool = True
        self._k_cat: torch.Tensor | None = None
        self._v_cat: torch.Tensor | None = None
        self._lo_cat: torch.Tensor | None = None
        self._hi_cat: torch.Tensor | None = None
        self._mu_cat: torch.Tensor | None = None
        self._rho_cat: torch.Tensor | None = None

    def clone(self) -> "CertifiedBlockArchive":
        """Exact fast snapshot for repeatable B=1 decode benchmarks (B12)."""
        dup = CertifiedBlockArchive(self.k_null.clone(), self.v_null.clone(), block_size=self.block_size)
        dup.k_blocks = [t.clone() for t in self.k_blocks]
        dup.v_blocks = [t.clone() for t in self.v_blocks]
        dup.box_lo = [t.clone() for t in self.box_lo]
        dup.box_hi = [t.clone() for t in self.box_hi]
        dup.ball_mu = [t.clone() for t in self.ball_mu]
        dup.ball_rho = list(self.ball_rho)
        dup.tail_k = [t.clone() for t in self.tail_k]
        dup.tail_v = [t.clone() for t in self.tail_v]
        dup.v_max = self.v_max
        dup.total_tokens = self.total_tokens
        dup._dirty = True
        return dup

    def _finalize_block(self, kb: torch.Tensor, vb: torch.Tensor) -> None:
        kb64 = kb.to(torch.float64)
        mu64 = kb64.mean(dim=0)
        eps64 = float(torch.finfo(torch.float64).eps)
        # Exact FP64 radius with outward Higham allowance + nextafter(+inf) so FP32 absorption never underestimates!
        rho_raw = float((kb64 - mu64).norm(dim=-1).max().item())
        gamma_d = (self.dk * eps64) / (1.0 - self.dk * eps64)
        rho_out = math.nextafter(rho_raw * (1.0 + 8.0 * gamma_d) + 8.0 * eps64 * max(1.0, float(kb64.abs().max().item())), math.inf)
        self.k_blocks.append(kb)
        self.v_blocks.append(vb)
        self.box_lo.append(kb64.amin(dim=0))
        self.box_hi.append(kb64.amax(dim=0))
        self.ball_mu.append(mu64)
        self.ball_rho.append(rho_out)
        self._dirty = True

    def push(self, k: torch.Tensor, v: torch.Tensor) -> None:
        kf = k.to(self.work_dtype)
        vf = v.to(self.work_dtype)
        self.tail_k.append(kf)
        self.tail_v.append(vf)
        vn = float(vf.to(torch.float64).norm().item())
        if vn > self.v_max:
            self.v_max = vn
        self.total_tokens += 1
        if len(self.tail_k) == self.block_size:
            self._finalize_block(torch.stack(self.tail_k, dim=0), torch.stack(self.tail_v, dim=0))
            self.tail_k.clear()
            self.tail_v.clear()

    def push_batch(self, keys: torch.Tensor, vals: torch.Tensor) -> None:
        """Vectorized batch append for fast prefill (exact match to repeated push())."""
        kf = keys.to(self.work_dtype)
        vf = vals.to(self.work_dtype)
        if kf.shape[0] == 0:
            return
        vn = float(vf.to(torch.float64).norm(dim=-1).max().item())
        if vn > self.v_max:
            self.v_max = vn
        if self.tail_k:
            kf = torch.cat([torch.stack(self.tail_k, dim=0), kf], dim=0)
            vf = torch.cat([torch.stack(self.tail_v, dim=0), vf], dim=0)
            self.tail_k.clear()
            self.tail_v.clear()
        self.total_tokens = len(self.k_blocks) * self.block_size + kf.shape[0]
        n_full = kf.shape[0] // self.block_size
        for b in range(n_full):
            s = b * self.block_size
            self._finalize_block(kf[s : s + self.block_size], vf[s : s + self.block_size])
        rem = kf.shape[0] - n_full * self.block_size
        if rem > 0:
            base = n_full * self.block_size
            for i in range(rem):
                self.tail_k.append(kf[base + i])
                self.tail_v.append(vf[base + i])

    def _ensure_cache(self) -> None:
        if not self._dirty or not self.k_blocks:
            return
        self._k_cat = torch.stack(self.k_blocks, dim=0)   # (n_blk, bs, dk)
        self._v_cat = torch.stack(self.v_blocks, dim=0)   # (n_blk, bs, dv)
        self._lo_cat = torch.stack(self.box_lo, dim=0)    # (n_blk, dk) FP64 exact
        self._hi_cat = torch.stack(self.box_hi, dim=0)    # (n_blk, dk) FP64 exact
        self._mu_cat = torch.stack(self.ball_mu, dim=0)   # (n_blk, dk) FP64 exact
        self._rho_cat = torch.tensor(self.ball_rho, dtype=torch.float64, device=self.device)
        self._dirty = False

    def certified_error_bound(self, delta: float, out_dtype: torch.dtype | None = None) -> float:
        """N2 Fix: Exact outward-rounded error certificate covering:
          (1) pruning mass 2*V_max*delta,
          (2) FP64 internal accumulation slack (with FP64 subnormal floor),
          (3) final output-dtype cast (relative 0.5*eps_o*sqrt(dv)*V_max + exact subnormal/FTZ floor sqrt(dv)*tiny_o).
        """
        dt = self.work_dtype if out_dtype is None else out_dtype
        eps64 = float(torch.finfo(torch.float64).eps)
        tiny64 = float(torch.finfo(torch.float64).tiny)
        f_out = torch.finfo(dt)
        acc_slack = 32.0 * eps64 * (self.dk + self.dv) * self.v_max + math.sqrt(float(self.dv)) * tiny64
        cast_slack = (
            (0.5 * float(f_out.eps) * math.sqrt(float(self.dv)) * self.v_max + math.sqrt(float(self.dv)) * float(f_out.tiny))
            if dt != torch.float64
            else 0.0
        )
        return 2.0 * self.v_max * delta + acc_slack + cast_slack

    def block_upper_bounds(self, q_scaled: torch.Tensor) -> torch.Tensor:
        """N2 Fix: Exact FP64 sound upper bound u_j(q) with Higham componentwise inner-product
        error bound gamma_d * (|q| @ |k_max|) + directed upward nextafter(+inf).
        Eliminates FP32 absorption/cancellation underestimates (e.g. q=(1,1), k=(4096, 2^-12)).
        """
        n_blk = len(self.k_blocks)
        if n_blk == 0:
            return q_scaled.new_empty(q_scaled.shape[0], 0, dtype=torch.float64)
        self._ensure_cache()
        assert_lo = self._lo_cat
        assert_hi = self._hi_cat
        assert_mu = self._mu_cat
        assert_rho = self._rho_cat
        require(assert_lo is not None and assert_hi is not None and assert_mu is not None and assert_rho is not None, "cache")
        eps64 = float(torch.finfo(torch.float64).eps)
        gamma_d = (self.dk * eps64) / (1.0 - self.dk * eps64)
        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)
            q_pos = q64.clamp_min(0.0)
            q_neg = q64.clamp_max(0.0)
            k_abs_max = torch.maximum(assert_lo.abs(), assert_hi.abs())  # (n_blk, dk)
            higham_box = 4.0 * gamma_d * (q64.abs() @ k_abs_max.T)
            u_box = q_pos @ assert_hi.T + q_neg @ assert_lo.T + higham_box
            q_norm = q64.norm(dim=-1, keepdim=True)
            higham_ball = 4.0 * gamma_d * (q64.abs() @ assert_mu.abs().T + q_norm * assert_rho.unsqueeze(0))
            u_ball = q64 @ assert_mu.T + q_norm * assert_rho.unsqueeze(0) + higham_ball
            ub = torch.minimum(u_box, u_ball)
            # Directed upward step by 2 FP64 ULPs guarantees ub >= exact_real_dot unconditionally!
            inf_t = torch.full_like(ub, float("inf"))
            ub = torch.nextafter(torch.nextafter(ub, inf_t), inf_t)
            return ub

    def query(self, q_scaled: torch.Tensor, delta: float = 0.0, min_keep_blocks: int = 4) -> torch.Tensor:
        """Query archive with H heads (q_scaled: (H, dk)).
        N2 Fix: ALL dot products, bounds, softmax, and value sums execute strictly in FP64 (zero FP32
        score-tie / cancellation mismatch between dense oracle and pruned readout), casting only the
        final (H, dv) output to orig_dtype (covered by certified_error_bound).
        """
        orig_dtype = q_scaled.dtype
        with _NoTF32(), torch.amp.autocast(device_type=q_scaled.device.type, enabled=False):
            q64 = q_scaled.to(torch.float64)
            H = q64.shape[0]
            n_blk = len(self.k_blocks)
            self.last_total_blocks = H * n_blk

            base_k_list = [self.k_null.to(torch.float64).unsqueeze(0)]
            base_v_list = [self.v_null.to(torch.float64).unsqueeze(0)]
            if self.tail_k:
                base_k_list.append(torch.stack(self.tail_k, dim=0).to(torch.float64))
                base_v_list.append(torch.stack(self.tail_v, dim=0).to(torch.float64))
            base_k64 = torch.cat(base_k_list, dim=0)
            base_v64 = torch.cat(base_v_list, dim=0)

            if n_blk == 0:
                probs = F.softmax(q64 @ base_k64.T, dim=-1)
                self.last_pruned_blocks = 0
                return (probs @ base_v64).to(orig_dtype)

            self._ensure_cache()
            k_cat = self._k_cat
            v_cat = self._v_cat
            require(k_cat is not None and v_cat is not None, "cache")

            if delta <= 0.0 or n_blk <= min_keep_blocks:
                all_k64 = torch.cat((base_k64, k_cat.to(torch.float64).reshape(-1, self.dk)), dim=0)
                all_v64 = torch.cat((base_v64, v_cat.to(torch.float64).reshape(-1, self.dv)), dim=0)
                probs = F.softmax(q64 @ all_k64.T, dim=-1)
                self.last_pruned_blocks = 0
                return (probs @ all_v64).to(orig_dtype)

            # Vectorized O(1)-sync cumulative mass pruning + retained-block dot/softmax/sum ALL in FP64!
            ub = self.block_upper_bounds(q64)  # (H, n_blk) FP64
            ub_sorted, order = ub.sort(dim=-1, descending=True)
            top_idx = order[:, :min_keep_blocks]
            top_k64 = k_cat[top_idx].to(torch.float64).reshape(H, min_keep_blocks * self.block_size, self.dk)
            lse_base = torch.logsumexp(q64 @ base_k64.T, dim=-1, keepdim=True)
            lse_top = torch.logsumexp((q64.unsqueeze(1) @ top_k64.transpose(-1, -2)).squeeze(1), dim=-1, keepdim=True)
            m_lb = torch.logaddexp(lse_base, lse_top)

            blk_mass = self.block_size * torch.exp((ub_sorted - m_lb).clamp_max(50.0))
            suffix_mass = blk_mass.flip(-1).cumsum(dim=-1).flip(-1)
            drop_if_keep_k = torch.cat((suffix_mass[:, 1:], torch.zeros(H, 1, dtype=torch.float64, device=self.device)), dim=-1)
            need_more = drop_if_keep_k > delta
            k_counts = (need_more.sum(dim=-1) + 1).clamp(min=min_keep_blocks, max=n_blk)
            k_max = int(k_counts.max().item())
            total_kept = int(k_counts.sum().item())
            self.last_pruned_blocks = H * n_blk - total_kept

            sel_idx = order[:, :k_max]
            sel_k64 = k_cat[sel_idx].to(torch.float64).reshape(H, k_max * self.block_size, self.dk)
            sel_v64 = v_cat[sel_idx].to(torch.float64).reshape(H, k_max * self.block_size, self.dv)
            blk_pos = torch.arange(k_max, device=self.device).unsqueeze(0)
            blk_valid = (blk_pos < k_counts.unsqueeze(1)).unsqueeze(-1).expand(-1, -1, self.block_size).reshape(H, -1)

            sc_base = q64 @ base_k64.T
            sc_sel = (q64.unsqueeze(1) @ sel_k64.transpose(-1, -2)).squeeze(1).masked_fill(~blk_valid, float("-inf"))
            probs = F.softmax(torch.cat((sc_base, sc_sel), dim=-1), dim=-1)
            p_base = probs[:, : base_k64.shape[0]]
            p_sel = probs[:, base_k64.shape[0] :]
            out64 = p_base @ base_v64 + (p_sel.unsqueeze(1) @ sel_v64).squeeze(1)
            return out64.to(orig_dtype)


# ---------------------------------------------------------------------------
# 2. Primary Clean v1 Architecture: FC-Net v1 (100% Learned, Zero Cheats)
# ---------------------------------------------------------------------------


@dataclass
class FCNetConfig:
    vocab_size: int = 256
    d_model: int = 128
    frame_size: int = 4
    n_fast_rows: int = 128
    n_views: int = 16       # 4 local multi-scale + 12 semantic episodic queries
    n_local_views: int = 4
    compiler_hidden: int = 2960
    k_loops: int = 4
    hd_heads: int = 4
    hd_head_dim: int = 16
    ep_k_dim: int = 32
    ep_v_dim: int = 64
    conv_kernel: int = 4
    clock_mode: str = "learned"  # "learned" | "rigid" | "random"
    static_compiler: bool = False
    static_mlp_hidden: int = 2124
    block_size: int = 16
    aux_clock_coef: float = 0.05


class HouseholderDeltaLayer(nn.Module):
    """Fast-clock persistent state tracker with beta = 2*sigmoid in (0, 2)."""

    def __init__(self, d_model: int, n_heads: int = 4, head_dim: int = 16):
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.head_dim = head_dim
        self.state_dim = n_heads * head_dim
        self.in_qkv = nn.Linear(d_model, 3 * self.state_dim, bias=False)
        self.in_ba = nn.Linear(d_model, 2 * n_heads, bias=False)
        self.dt_bias = nn.Parameter(torch.full((n_heads,), -2.0))
        self.A_log = nn.Parameter(torch.zeros(n_heads))
        self.norm = RMSNorm(head_dim)
        self.out_proj = nn.Linear(self.state_dim, d_model, bias=False)

    def forward(
        self,
        x: torch.Tensor,
        initial_state: torch.Tensor | None = None,
        return_state: bool = False,
    ) -> torch.Tensor | tuple[torch.Tensor, torch.Tensor]:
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
        y = self.out_proj(self.norm(y).reshape(B, T, self.state_dim))
        return (y, state) if return_state else y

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
        y, next_state = step_gated_delta_rule(q, k, v, g=g, beta=beta, state=state)
        return self.out_proj(self.norm(y).reshape(B, self.state_dim)), next_state


def causal_valid_surprise_targets(
    fast_ce: torch.Tensor,
    valid_mask: torch.Tensor,
    vocab_size: int = 256,
    ema_alpha: float = 0.1,
) -> torch.Tensor:
    """B4 Fix: Strictly causal, valid-only running EMA surprise target.

    For each position t, baseline[t] depends ONLY on valid_mask[:, :t] and fast_ce[:, :t].
    Ignored targets (valid_mask == False) never update or contaminate the baseline.
    """
    B, T = fast_ce.shape
    work_dtype = torch.float64 if fast_ce.dtype == torch.float64 else torch.float32
    ce_f = fast_ce.to(work_dtype)
    init_val = math.log(float(vocab_size))
    running = torch.full((B,), init_val, dtype=work_dtype, device=fast_ce.device)
    baselines = torch.empty((B, T), dtype=work_dtype, device=fast_ce.device)
    for t in range(T):
        baselines[:, t] = running
        v_t = valid_mask[:, t]
        updated = (1.0 - ema_alpha) * running + ema_alpha * ce_f[:, t]
        running = torch.where(v_t, updated, running)
    return (ce_f > baselines).to(fast_ce.dtype)


class FCNet(nn.Module):
    """FC-Net v1: Frame-Compiled Semantic-Memory Equilibrium Network (100% learned)."""

    def __init__(self, cfg: FCNetConfig):
        super().__init__()
        self.cfg = cfg
        D = cfg.d_model
        R = cfg.n_views
        R_loc = cfg.n_local_views
        R_ret = R - R_loc
        require(R_loc == 4 and R_ret >= 1, "FCNet expects 4 local views + >=1 semantic retrieval views")
        self.r_loc = R_loc
        self.r_ret = R_ret
        self.register_buffer("local_lags", torch.tensor([0, 1, 2, 4], dtype=torch.long), persistent=False)

        self.embed = nn.Embedding(cfg.vocab_size, D)
        self.conv = nn.Conv1d(D, D, kernel_size=cfg.conv_kernel, groups=D, bias=False)
        self.pre_norm = RMSNorm(D)
        self.hd_state = HouseholderDeltaLayer(D, n_heads=cfg.hd_heads, head_dim=cfg.hd_head_dim)

        self.kv_proj = nn.Linear(D, cfg.ep_k_dim + cfg.ep_v_dim, bias=False)
        self.q_fast_proj = nn.Linear(D, cfg.ep_k_dim, bias=False)
        self.k_norm = RMSNorm(cfg.ep_k_dim)
        self.qf_norm = RMSNorm(cfg.ep_k_dim)
        self.null_k = nn.Parameter(torch.randn(cfg.ep_k_dim) * 0.02)
        self.null_v = nn.Parameter(torch.zeros(cfg.ep_v_dim))
        self.fast_mem_out = nn.Linear(cfg.ep_v_dim, D, bias=False)
        self.live_norm = RMSNorm(D)

        if not cfg.static_compiler:
            self.q_slow_proj = nn.Linear(D, R_ret * cfg.ep_k_dim, bias=False)
            self.qs_norm = RMSNorm(cfg.ep_k_dim)
            self.log_temp = nn.Parameter(torch.zeros(1 + R_ret))
            self.slow_mem_out = nn.Linear(cfg.ep_v_dim, D, bias=False)
            self.clk_weight = nn.Parameter(torch.randn(D) / math.sqrt(D))
            self.clk_bias = nn.Parameter(torch.tensor(-0.5))
            self.P = nn.Parameter(torch.randn(R, D) * 0.15)
            self.U = nn.Parameter(torch.randn(D, cfg.compiler_hidden) / math.sqrt(1.5 * D))
            self.V = nn.Parameter(torch.randn(cfg.compiler_hidden, D) / math.sqrt(cfg.compiler_hidden))
            self.g = nn.Parameter(torch.zeros(D))
            self.u1 = nn.Parameter(torch.randn(D) / math.sqrt(D))
            self.u2 = nn.Parameter(torch.randn(D) / math.sqrt(D))
        else:
            self.log_temp = nn.Parameter(torch.zeros(1))
            self.static_gate_up = nn.Linear(D, 2 * cfg.static_mlp_hidden, bias=False)
            self.static_down = nn.Linear(cfg.static_mlp_hidden, D, bias=False)
            self.static_Z = nn.Parameter(torch.randn(R, D) * 0.15)

        self.F_rows = nn.Parameter(torch.randn(cfg.n_fast_rows, D) / math.sqrt(D))
        self.O_head = nn.Parameter(torch.randn(cfg.n_fast_rows + R, cfg.vocab_size) / math.sqrt(cfg.n_fast_rows + R))
        self._init_weights()

    def _init_weights(self) -> None:
        nn.init.normal_(self.embed.weight, std=0.02)
        nn.init.normal_(self.conv.weight, std=0.02)
        for m in (self.hd_state.in_qkv, self.hd_state.in_ba, self.hd_state.out_proj,
                  self.kv_proj, self.q_fast_proj, self.fast_mem_out):
            nn.init.normal_(m.weight, std=1.0 / math.sqrt(m.in_features))
        if not self.cfg.static_compiler:
            for m in (self.q_slow_proj, self.slow_mem_out):
                nn.init.normal_(m.weight, std=1.0 / math.sqrt(m.in_features))
        else:
            nn.init.normal_(self.static_gate_up.weight, std=1.0 / math.sqrt(self.cfg.d_model))
            nn.init.normal_(self.static_down.weight, std=1.0 / math.sqrt(self.cfg.static_mlp_hidden))

    def equilibrium_update(self, anchor: torch.Tensor, z: torch.Tensor) -> torch.Tensor:
        """Certified contracting map: Lip <= 0.75 * ||sigmoid(g)||_inf < 0.75 unconditionally."""
        mixed_rows = 2.0 * z.mean(dim=-2, keepdim=True) - z
        mixed_cols = apply_householder(apply_householder(mixed_rows, self.u1.to(z.dtype)), self.u2.to(z.dtype))
        gain = (0.75 * torch.sigmoid(self.g)).to(z.dtype)
        return torch.tanh(anchor + mixed_cols * gain)

    def compile_rows(self, views: torch.Tensor, f_b: torch.Tensor, clk_score: torch.Tensor) -> torch.Tensor:
        f_exp = f_b.unsqueeze(-2)
        p_cast = self.P.to(views.dtype)
        x_in = views * (1.0 + 0.5 * f_exp) + 0.5 * f_exp + p_cast
        clk_scale = (1.0 + 0.1 * torch.tanh(clk_score)).to(views.dtype).unsqueeze(-1).unsqueeze(-1)
        anchor = (F.silu(x_in @ self.U.to(views.dtype)) @ self.V.to(views.dtype)) * clk_scale
        z = p_cast.expand_as(anchor)
        for _ in range(self.cfg.k_loops):
            z = self.equilibrium_update(anchor, z)
        return z

    def emit(self, f: torch.Tensor, z: torch.Tensor) -> torch.Tensor:
        fixed = f @ self.F_rows.to(f.dtype).T
        dyn = (z.to(f.dtype) @ f.unsqueeze(-1)).squeeze(-1)
        h = F.silu(torch.cat((fixed, dyn), dim=-1) / math.sqrt(self.cfg.d_model))
        return h @ self.O_head.to(h.dtype)

    def _fast_only_logits(self, f: torch.Tensor) -> torch.Tensor:
        h = F.silu((f @ self.F_rows.to(f.dtype).T) / math.sqrt(self.cfg.d_model))
        return h @ self.O_head[: self.cfg.n_fast_rows].to(h.dtype)

    def _compute_releases(
        self,
        clk_scores: torch.Tensor,
        phase_offsets: torch.Tensor | None = None,
    ) -> torch.Tensor:
        """Strictly causal frame releases: at most 1 per aligned C-byte frame, ZERO tail forcing."""
        B, T = clk_scores.shape
        C = self.cfg.frame_size
        n_full = T // C
        if self.cfg.clock_mode == "rigid":
            rel = torch.zeros(B, T, dtype=torch.bool, device=clk_scores.device)
            if n_full > 0:
                idx = torch.arange(C - 1, n_full * C, C, device=clk_scores.device)
                rel[:, idx] = True
            return rel
        if self.cfg.clock_mode == "random":
            rel = torch.zeros(B, T, dtype=torch.bool, device=clk_scores.device)
            if phase_offsets is None:
                gen = torch.Generator(device="cpu").manual_seed(370)
                phase_offsets = torch.randint(0, C, (B, (T + C - 1) // C), generator=gen).to(clk_scores.device)
            n_frames = (T + C - 1) // C
            pos = torch.arange(n_frames, device=clk_scores.device).unsqueeze(0) * C + phase_offsets[:, :n_frames]
            valid = pos < T
            b_idx = torch.arange(B, device=clk_scores.device).unsqueeze(1).expand_as(pos)
            rel[b_idx[valid], pos[valid]] = True
            return rel

        pad = (C - T % C) % C
        trig = clk_scores > 0.0
        trig_pad = F.pad(trig, (0, pad), value=False) if pad > 0 else trig
        frames = trig_pad.view(B, -1, C)
        offs = torch.arange(C, device=clk_scores.device)
        first_off = torch.where(frames, offs, C - 1).amin(dim=-1)
        rel_pad = first_off.unsqueeze(-1) == offs
        return rel_pad.view(B, -1)[:, :T]

    def forward(
        self,
        input_ids: torch.Tensor,
        targets: torch.Tensor | None = None,
        phase_offsets: torch.Tensor | None = None,
        return_trace: bool = False,
    ):
        B, T = input_ids.shape
        D = self.cfg.d_model
        x = self.embed(input_ids)
        x_pad = F.pad(x.transpose(1, 2), (self.cfg.conv_kernel - 1, 0))
        x_conv = F.conv1d(x_pad, self.conv.weight.to(x.dtype), groups=D).transpose(1, 2)
        h_conv = self.pre_norm(x + x_conv)
        h_pre = self.pre_norm(h_conv + self.hd_state(h_conv).to(h_conv.dtype))

        k_tok, v_tok = self.kv_proj(h_pre).split([self.cfg.ep_k_dim, self.cfg.ep_v_dim], dim=-1)
        k_tok = self.k_norm(k_tok)
        k_all = torch.cat((self.null_k.to(k_tok.dtype).view(1, 1, -1).expand(B, 1, -1), k_tok), dim=1)
        v_all = torch.cat((self.null_v.to(v_tok.dtype).view(1, 1, -1).expand(B, 1, -1), v_tok), dim=1)

        scale_base = self.cfg.ep_k_dim ** -0.5
        t_fast = (self.log_temp[0].clamp(-2.0, 3.0).exp() * scale_base).to(k_tok.dtype)
        qf = self.qf_norm(self.q_fast_proj(h_pre)).to(k_tok.dtype) * t_fast
        mask_fast = torch.ones(T, T + 1, dtype=torch.bool, device=x.device).tril(0)
        if x.dtype == torch.float64:
            sc = (qf @ k_all.transpose(-1, -2)).masked_fill(~mask_fast, float("-inf"))
            m_fast = F.softmax(sc, dim=-1) @ v_all
        else:
            m_fast = F.scaled_dot_product_attention(
                qf.unsqueeze(1), k_all.unsqueeze(1), v_all.unsqueeze(1), attn_mask=mask_fast, scale=1.0
            ).squeeze(1)

        f = self.live_norm(h_pre + self.fast_mem_out(m_fast).to(h_pre.dtype))

        if self.cfg.static_compiler:
            gate, up = self.static_gate_up(f).chunk(2, dim=-1)
            f_out = self.live_norm(f + self.static_down(F.silu(gate) * up).to(f.dtype))
            z = self.static_Z.to(f_out.dtype).view(1, 1, self.cfg.n_views, D).expand(B, T, -1, -1)
            logits = self.emit(f_out, z)
            aux = logits.new_zeros(())
            if return_trace:
                return logits, aux, {"release": torch.zeros(B, T, dtype=torch.bool, device=x.device), "f": f_out, "z": z}
            return logits, aux

        clk_scores = F.linear(f, self.clk_weight.to(f.dtype).unsqueeze(0), self.clk_bias.to(f.dtype)).squeeze(-1)
        release = self._compute_releases(clk_scores, phase_offsets=phase_offsets)

        rel_b, rel_t = torch.nonzero(release, as_tuple=True)
        n_rel = rel_t.numel()
        if n_rel > 0:
            f_padded = F.pad(f, (0, 0, 1, 0))
            loc_idx = (rel_t[:, None] - self.local_lags[None, :] + 1).clamp_min(0)
            loc_views = f_padded[rel_b[:, None], loc_idx]  # (n_rel, 4, D)

            f_rel = f[rel_b, rel_t]
            t_slow = (self.log_temp[1:].clamp(-2.0, 3.0).exp() * scale_base).to(k_all.dtype)
            qs = self.qs_norm(self.q_slow_proj(f_rel).view(n_rel, self.r_ret, self.cfg.ep_k_dim)).to(k_all.dtype)
            qs = qs * t_slow.view(1, self.r_ret, 1)

            # B1 Fix: align slow_mem_out dtype cleanly onto ret_views under AMP autocast!
            ret_views = f.new_empty(n_rel, self.r_ret, D)
            for bi in range(B):
                sel = rel_b == bi
                if not sel.any():
                    continue
                t_bi = rel_t[sel]
                q_bi = qs[sel].transpose(0, 1)
                k_bi = k_all[bi]
                v_bi = v_all[bi]
                j_idx = torch.arange(T + 1, device=x.device).unsqueeze(0)
                cmask = j_idx <= (t_bi.unsqueeze(1) + 1)
                if x.dtype == torch.float64:
                    sc_s = (q_bi @ k_bi.T).masked_fill(~cmask.unsqueeze(0), float("-inf"))
                    m_bi = (F.softmax(sc_s, dim=-1) @ v_bi).transpose(0, 1)
                else:
                    m_bi = F.scaled_dot_product_attention(
                        q_bi.unsqueeze(0),
                        k_bi.unsqueeze(0).unsqueeze(0).expand(1, self.r_ret, -1, -1),
                        v_bi.unsqueeze(0).unsqueeze(0).expand(1, self.r_ret, -1, -1),
                        attn_mask=cmask.unsqueeze(0).unsqueeze(0),
                        scale=1.0,
                    ).squeeze(0).transpose(0, 1)
                ret_views[sel] = self.slow_mem_out(m_bi).to(ret_views.dtype)

            views = torch.cat((loc_views, ret_views), dim=1)
            rows = self.compile_rows(views, f_rel, clk_scores[rel_b, rel_t])
            slot = release.long().cumsum(dim=1)
            counts = release.long().sum(dim=1)
            base = counts.cumsum(dim=0) - counts
            addr = torch.where(slot > 0, slot + base[:, None], 0)
            z = F.pad(rows, (0, 0, 0, 0, 1, 0))[addr]
        else:
            z = f.new_zeros(B, T, self.cfg.n_views, D)

        logits = self.emit(f, z)

        # B3 + B4 Fix: Strictly causal, valid-only running EMA surprise targets AND clk_scores kept IN autograd graph!
        aux_loss = logits.new_zeros(())
        surp_tgt_out = None
        if targets is not None and self.cfg.clock_mode == "learned" and self.cfg.aux_clock_coef > 0.0:
            valid_tgt = targets != -100
            if valid_tgt.any():
                with torch.no_grad():
                    fast_logits = self._fast_only_logits(f.detach())
                    fast_ce = F.cross_entropy(
                        fast_logits.reshape(-1, self.cfg.vocab_size).float(),
                        targets.reshape(-1),
                        reduction="none",
                        ignore_index=-100,
                    ).view(B, T)
                    surp_tgt_out = causal_valid_surprise_targets(fast_ce, valid_tgt, vocab_size=self.cfg.vocab_size)
                # clk_scores is OUTSIDE no_grad -> exact BCE gradients flow directly to clk_weight & clk_bias!
                aux_loss = self.cfg.aux_clock_coef * F.binary_cross_entropy_with_logits(
                    clk_scores[valid_tgt].float(), surp_tgt_out[valid_tgt].float()
                ).to(logits.dtype)

        if return_trace:
            return logits, aux_loss, {
                "release": release,
                "f": f,
                "z": z,
                "clk_scores": clk_scores,
                "surp_tgt": surp_tgt_out,
            }
        return logits, aux_loss


class FCNetStream:
    """Exact O(1)-step incremental B=1 streaming decoder for FCNet with vectorized prefill & snapshot clone."""

    def __init__(self, model: FCNet, certified_delta: float = 0.0, phase_offsets: list[int] | None = None):
        self.m = model
        self.cfg = model.cfg
        self.certified_delta = certified_delta
        self.phase_offsets = phase_offsets
        self.device = model.embed.weight.device
        self.dtype = model.embed.weight.dtype
        self.work_dtype = torch.float64 if self.dtype == torch.float64 else torch.float32
        D = self.cfg.d_model
        self.t = 0
        self.conv_buf = torch.zeros(D, self.cfg.conv_kernel - 1, dtype=self.dtype, device=self.device)
        self.hd_state = torch.zeros(
            1, self.cfg.hd_heads, self.cfg.hd_head_dim, self.cfg.hd_head_dim, dtype=self.work_dtype, device=self.device
        )
        self.archive = CertifiedBlockArchive(model.null_k, model.null_v, block_size=self.cfg.block_size)
        self.f_ring = torch.zeros(5, D, dtype=self.dtype, device=self.device)
        self.z = torch.zeros(self.cfg.n_views, D, dtype=self.dtype, device=self.device)
        self.frame_closed = False
        self.release_positions: list[int] = []

    def clone(self, certified_delta: float | None = None) -> "FCNetStream":
        dup = FCNetStream(
            self.m,
            certified_delta=(self.certified_delta if certified_delta is None else certified_delta),
            phase_offsets=(list(self.phase_offsets) if self.phase_offsets is not None else None),
        )
        dup.t = self.t
        dup.conv_buf = self.conv_buf.clone()
        dup.hd_state = self.hd_state.clone()
        dup.archive = self.archive.clone()
        dup.f_ring = self.f_ring.clone()
        dup.z = self.z.clone()
        dup.frame_closed = self.frame_closed
        dup.release_positions = list(self.release_positions)
        return dup

    @torch.no_grad()
    def prefill(self, token_ids: list[int]) -> torch.Tensor:
        """Vectorized fast prefill matching repeated step() to <1e-12 FP64 (B11 fix)."""
        require(self.t == 0, "prefill expects a fresh FCNetStream at t==0")
        T = len(token_ids)
        require(T >= 1, "prefill requires >=1 token")
        m = self.m
        cfg = self.cfg
        D = cfg.d_model
        inp = torch.tensor([token_ids], dtype=torch.long, device=self.device)
        x = m.embed(inp)  # (1, T, D)
        x_pad = F.pad(x.transpose(1, 2), (cfg.conv_kernel - 1, 0))
        self.conv_buf = x_pad[0, :, -(cfg.conv_kernel - 1) :].clone()
        x_conv = F.conv1d(x_pad, m.conv.weight.to(x.dtype), groups=D).transpose(1, 2)
        h_conv = m.pre_norm(x + x_conv)
        hd_out, self.hd_state = m.hd_state(h_conv, initial_state=self.hd_state, return_state=True)
        h_pre = m.pre_norm(h_conv + hd_out.to(h_conv.dtype))

        k_tok, v_tok = m.kv_proj(h_pre).split([cfg.ep_k_dim, cfg.ep_v_dim], dim=-1)
        k_tok = m.k_norm(k_tok)
        k_all = torch.cat((m.null_k.to(k_tok.dtype).view(1, 1, -1), k_tok), dim=1)
        v_all = torch.cat((m.null_v.to(v_tok.dtype).view(1, 1, -1), v_tok), dim=1)

        scale_base = cfg.ep_k_dim ** -0.5
        t_fast = (m.log_temp[0].clamp(-2.0, 3.0).exp() * scale_base).to(k_tok.dtype)
        qf = m.qf_norm(m.q_fast_proj(h_pre)).to(k_tok.dtype) * t_fast
        mask_fast = torch.ones(T, T + 1, dtype=torch.bool, device=self.device).tril(0)
        if self.dtype == torch.float64:
            sc = (qf @ k_all.transpose(-1, -2)).masked_fill(~mask_fast, float("-inf"))
            m_fast = F.softmax(sc, dim=-1) @ v_all
        else:
            m_fast = F.scaled_dot_product_attention(
                qf.unsqueeze(1), k_all.unsqueeze(1), v_all.unsqueeze(1), attn_mask=mask_fast, scale=1.0
            ).squeeze(1)
        f = m.live_norm(h_pre + m.fast_mem_out(m_fast).to(h_pre.dtype))  # (1, T, D)

        # Populate CertifiedBlockArchive in one vectorized batch pass!
        self.archive.push_batch(k_tok[0], v_tok[0])

        # Populate 5-slot ring buffer: slot 0 = f[T-1], slot k = f[T-1-k]
        self.f_ring.zero_()
        n_copy = min(5, T)
        for lag in range(n_copy):
            self.f_ring[lag] = f[0, T - 1 - lag]

        self.t = T
        if cfg.static_compiler:
            gate, up = m.static_gate_up(f[0, -1]).chunk(2, dim=-1)
            f_out = m.live_norm(f[0, -1] + m.static_down(F.silu(gate) * up).to(f.dtype))
            return m.emit(f_out.unsqueeze(0), m.static_Z.unsqueeze(0)).squeeze(0)

        clk_scores = F.linear(f, m.clk_weight.to(f.dtype).unsqueeze(0), m.clk_bias.to(f.dtype)).squeeze(-1)  # (1, T)
        po = None
        if cfg.clock_mode == "random" and self.phase_offsets is not None:
            po = torch.tensor([self.phase_offsets], dtype=torch.long, device=self.device)
        release = m._compute_releases(clk_scores, phase_offsets=po)[0]  # (T,)
        rel_idx = torch.nonzero(release, as_tuple=False).squeeze(-1).tolist()
        self.release_positions = rel_idx

        C = cfg.frame_size
        rem = T % C
        if rem == 0:
            self.frame_closed = False
        else:
            frame_start = T - rem
            self.frame_closed = any(r >= frame_start for r in rel_idx)

        if rel_idx:
            last_b = rel_idx[-1]
            f_padded = F.pad(f[0], (0, 0, 1, 0))
            loc_pos = (last_b - m.local_lags + 1).clamp_min(0)
            loc_views = f_padded[loc_pos]
            f_b = f[0, last_b]
            t_slow = (m.log_temp[1:].clamp(-2.0, 3.0).exp() * scale_base).to(k_all.dtype)
            qs = m.qs_norm(m.q_slow_proj(f_b).view(m.r_ret, cfg.ep_k_dim)).to(k_all.dtype) * t_slow.unsqueeze(-1)
            k_vis = k_all[0, : last_b + 2]
            v_vis = v_all[0, : last_b + 2]
            if self.dtype == torch.float64:
                m_b = F.softmax(qs @ k_vis.T, dim=-1) @ v_vis
            else:
                m_b = F.scaled_dot_product_attention(
                    qs.unsqueeze(0).unsqueeze(2),
                    k_vis.unsqueeze(0).unsqueeze(0).expand(1, m.r_ret, -1, -1),
                    v_vis.unsqueeze(0).unsqueeze(0).expand(1, m.r_ret, -1, -1),
                    scale=1.0,
                ).squeeze(0).squeeze(1)
            ret_views = m.slow_mem_out(m_b).to(loc_views.dtype)
            views = torch.cat((loc_views, ret_views), dim=0)
            self.z = m.compile_rows(views, f_b, clk_scores[0, last_b])
        return m.emit(f[0, -1].unsqueeze(0), self.z.unsqueeze(0)).squeeze(0)

    def step(self, token_id: int) -> tuple[torch.Tensor, bool]:
        m = self.m
        cfg = self.cfg
        x_t = m.embed.weight[token_id]
        conv_in = torch.cat((self.conv_buf, x_t.unsqueeze(1)), dim=1)
        self.conv_buf = conv_in[:, 1:]
        x_conv = (conv_in * m.conv.weight.to(x_t.dtype).squeeze(1)).sum(dim=1)
        h_conv = m.pre_norm(x_t + x_conv)
        hd_out, self.hd_state = m.hd_state.step(h_conv.unsqueeze(0), self.hd_state)
        h_pre = m.pre_norm(h_conv + hd_out.squeeze(0).to(h_conv.dtype))

        k_t, v_t = m.kv_proj(h_pre).split([cfg.ep_k_dim, cfg.ep_v_dim], dim=-1)
        k_t = m.k_norm(k_t)
        scale_base = cfg.ep_k_dim ** -0.5
        t_fast = (m.log_temp[0].clamp(-2.0, 3.0).exp() * scale_base).to(k_t.dtype)
        qf = (m.qf_norm(m.q_fast_proj(h_pre)).to(k_t.dtype) * t_fast).unsqueeze(0)
        m_fast = self.archive.query(qf, delta=self.certified_delta).squeeze(0)
        f_t = m.live_norm(h_pre + m.fast_mem_out(m_fast).to(h_pre.dtype))
        self.archive.push(k_t, v_t)

        self.f_ring = torch.cat((f_t.unsqueeze(0), self.f_ring[:-1]), dim=0)

        if cfg.static_compiler:
            gate, up = m.static_gate_up(f_t).chunk(2, dim=-1)
            f_out = m.live_norm(f_t + m.static_down(F.silu(gate) * up).to(f_t.dtype))
            logits = m.emit(f_out.unsqueeze(0), m.static_Z.unsqueeze(0)).squeeze(0)
            self.t += 1
            return logits, False

        C = cfg.frame_size
        off = self.t % C
        if off == 0:
            self.frame_closed = False
        clk_score = (f_t * m.clk_weight.to(f_t.dtype)).sum() + m.clk_bias.to(f_t.dtype).squeeze(0)
        if cfg.clock_mode == "rigid":
            fire = off == (C - 1)
        elif cfg.clock_mode == "random":
            frame_idx = self.t // C
            target_off = self.phase_offsets[frame_idx] if self.phase_offsets is not None else (C - 1)
            fire = off == target_off
        else:
            fire = (not self.frame_closed) and (bool(clk_score.item() > 0.0) or off == (C - 1))
        self.frame_closed = self.frame_closed or fire

        if fire:
            self.release_positions.append(self.t)
            loc_views = self.f_ring[m.local_lags]
            t_slow = (m.log_temp[1:].clamp(-2.0, 3.0).exp() * scale_base).to(k_t.dtype)
            qs = m.qs_norm(m.q_slow_proj(f_t).view(m.r_ret, cfg.ep_k_dim)).to(k_t.dtype) * t_slow.unsqueeze(-1)
            ret_v = self.archive.query(qs, delta=self.certified_delta)
            ret_views = m.slow_mem_out(ret_v).to(loc_views.dtype)
            views = torch.cat((loc_views, ret_views), dim=0)
            self.z = m.compile_rows(views, f_t, clk_score)

        logits = m.emit(f_t.unsqueeze(0), self.z.unsqueeze(0)).squeeze(0)
        self.t += 1
        return logits, fire


# ---------------------------------------------------------------------------
# 3. Matched Llama/RoPE Baseline (Exact 962,944 Params, B5 Fixed!)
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
        # B5 Fix: ALWAYS enforce causality when T > 1, whether fresh cached prefill (S==T) or continuation (S>T)!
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
            cache_i = kv_caches[i] if kv_caches is not None else None
            x = blk(x, cos, sin, kv_cache=cache_i)
        logits = self.lm_head(self.final_norm(x))
        return logits, logits.new_zeros(())


class LlamaStream:
    def __init__(self, model: LlamaRoPE):
        self.m = model
        self.caches = [[None, None] for _ in range(model.cfg.n_layers)]
        self.t = 0

    def clone(self) -> "LlamaStream":
        dup = LlamaStream(self.m)
        dup.t = self.t
        dup.caches = [[c[0].clone() if c[0] is not None else None, c[1].clone() if c[1] is not None else None] for c in self.caches]
        return dup

    def step(self, token_id: int) -> torch.Tensor:
        inp = torch.tensor([[token_id]], dtype=torch.long, device=self.m.embed.weight.device)
        logits, _ = self.m(inp, kv_caches=self.caches, offset=self.t)
        self.t += 1
        return logits[0, 0]


# ---------------------------------------------------------------------------
# 4. Matched Qwen4-Mini Baseline (Exact 962,944 Params, Hardened!)
# ---------------------------------------------------------------------------


@dataclass
class Qwen4MiniConfig:
    vocab_size: int = 256
    d_model: int = 128
    n_layers: int = 4          # 3 GatedDeltaNet + 1 QSA IndexedAttention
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
    """Faithful scaled QSA Indexed Attention with deterministic block-index tie-breaking."""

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
                    blk_toks = input_ids[:, : n_blk * self.gs].view(B, n_blk, self.gs)
                    has_tgt = (blk_toks.unsqueeze(1) == targets.unsqueeze(-1).unsqueeze(-1)).any(dim=-1) & valid_blk.unsqueeze(0)
                    has_any = has_tgt.any(dim=-1) & (targets != -100)
                    if has_any.any():
                        raw_logits = (raw_dots.sum(dim=1) / math.sqrt(self.ihd)).masked_fill(~valid_blk.unsqueeze(0), float("-inf"))
                        log_p = F.log_softmax(raw_logits[has_any], dim=-1)
                        tgt_dist = has_tgt[has_any].to(work_dtype)
                        tgt_dist = tgt_dist / tgt_dist.sum(dim=-1, keepdim=True)
                        idx_aux = (-(tgt_dist * log_p.masked_fill(tgt_dist == 0, 0.0)).sum(dim=-1).mean()).to(x.dtype)
                # Deterministic tie-breaking via stable sort by block index (fixes prefix tie-drift!)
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
            one_hot = F.one_hot(top_i, num_classes=self.E).to(work_dtype).sum(dim=1)
            aux = (self.E * (one_hot.mean(dim=0) * r_probs.mean(dim=0)).sum()).to(xf.dtype)

        # Exact per-token path in FP64 CPU verification (0.0 causal leak), compact grouped dispatch on GPU/BF16!
        if xf.dtype == torch.float64 and xf.shape[0] <= 256:
            gu_w = self.exp_gu[top_i]
            h_gu = torch.matmul(gu_w, xf.unsqueeze(1).unsqueeze(-1)).squeeze(-1)
            g, u = h_gu.chunk(2, dim=-1)
            act = F.silu(g) * u
            dn_w = self.exp_dn[top_i]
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


# ---------------------------------------------------------------------------
# 5. Registry, Parameter Audit, & Dual Algorithmic + Executed FLOP Ledgers (B7)
# ---------------------------------------------------------------------------


def build_arm(arm: str) -> nn.Module:
    """Build any Stage-1 architecture arm with <=0.1% parameter parity (~963K params)."""
    if arm == "fc_net":
        return FCNet(FCNetConfig(clock_mode="learned", k_loops=4, static_compiler=False))
    if arm == "fc_rigid":
        return FCNet(FCNetConfig(clock_mode="rigid", k_loops=4, static_compiler=False))
    if arm == "fc_random":
        return FCNet(FCNetConfig(clock_mode="random", k_loops=4, static_compiler=False))
    if arm == "fc_k1":
        return FCNet(FCNetConfig(clock_mode="learned", k_loops=1, static_compiler=False))
    if arm == "fc_static":
        return FCNet(FCNetConfig(clock_mode="rigid", k_loops=1, static_compiler=True))
    if arm == "llama":
        return LlamaRoPE(LlamaConfig())
    if arm == "qwen4_mini":
        return Qwen4Mini(Qwen4MiniConfig())
    raise ValueError(f"Unknown arm: {arm}")


def count_params(model: nn.Module) -> int:
    return sum(p.numel() for p in model.parameters() if p.requires_grad)


def charged_train_macs_per_seq(
    arm: str,
    t: int,
    actual_releases: int | None = None,
    release_prefix_sum: int | None = None,
    executed: bool = False,
) -> int:
    """B7 Fix: Exact dual algorithmic & executed forward MACs per sequence of length t.

    - Distinguishes K=1 vs K=4 equilibrium work and includes clock + fast-aux head MACs.
    - Uses exact observed release_prefix_sum = sum(b_i + 2) when supplied (actual release density!).
    - In executed=True mode, accounts for ALL explicit dense matmuls actually run in PyTorch:
        * FC fast attention dense mask (T*(T+1)*(dk+dv) = 6,316,032 vs 3,158,016 causal at T=256),
        * Chunk gated-delta 3 explicit cs^2*hd matmuls (kb@k^T, q@k^T, intra@vn = 1,572,864 per HD layer at T=256),
        * Qwen4MiniQSA dense indexer (96*T*(T//4) = 1,572,864 vs 780,288) & dense attention scores (2*128*T^2).
    """
    cs = min(32, t) if t > 0 else 1
    nc = (t + cs - 1) // cs if t > 0 else 0
    if arm in ("fc_net", "fc_rigid", "fc_random", "fc_k1"):
        cfg = FCNetConfig(k_loops=(1 if arm == "fc_k1" else 4))
        D, H, R, N, V = cfg.d_model, cfg.compiler_hidden, cfg.n_views, cfg.n_fast_rows, cfg.vocab_size
        sd = cfg.hd_heads * cfg.hd_head_dim
        fast_aux = (N * D + N * V) if (arm in ("fc_net", "fc_k1")) else 0
        fast_per_tok = (
            D * cfg.conv_kernel
            + D * (3 * sd + 2 * cfg.hd_heads) + sd * D + cfg.hd_heads * 3 * (cfg.hd_head_dim ** 2)
            + D * (cfg.ep_k_dim + cfg.ep_v_dim + cfg.ep_k_dim) + cfg.ep_v_dim * D
            + D
            + N * D + R * D + (N + R) * V
            + fast_aux
        )
        # Executed FC fast attention uses explicit attn_mask over full (T, T+1): 6,316,032 vs 3,158,016 at T=256!
        fast_attn = (t * (t + 1) if executed else (t * (t + 1) // 2)) * (cfg.ep_k_dim + cfg.ep_v_dim)
        # Executed chunk UT-transform runs 3 explicit (cs, cs) matmuls per chunk (1,572,864 at T=256)!
        chunk_extra = (3 * nc * cfg.hd_heads * cs * cs * cfg.hd_head_dim) if executed else 0
        n_rel = (t // cfg.frame_size) if actual_releases is None else actual_releases
        r_ret = R - cfg.n_local_views
        eq_work = cfg.k_loops * R * (4 * D + D)
        slow_per_rel = D * r_ret * cfg.ep_k_dim + r_ret * cfg.ep_v_dim * D + 2 * R * D * H + eq_work
        if executed:
            slow_attn = n_rel * (t + 1) * r_ret * (cfg.ep_k_dim + cfg.ep_v_dim)
        else:
            if release_prefix_sum is not None:
                pref_sum = release_prefix_sum
            else:
                pref_sum = sum(min(t + 1, (m + 1) * cfg.frame_size + 1) for m in range(n_rel))
            slow_attn = pref_sum * r_ret * (cfg.ep_k_dim + cfg.ep_v_dim)
        return t * fast_per_tok + fast_attn + chunk_extra + n_rel * slow_per_rel + slow_attn
    if arm == "fc_static":
        cfg = FCNetConfig(static_compiler=True)
        D, N, R, V = cfg.d_model, cfg.n_fast_rows, cfg.n_views, cfg.vocab_size
        sd = cfg.hd_heads * cfg.hd_head_dim
        per_tok = (
            D * cfg.conv_kernel
            + D * (3 * sd + 2 * cfg.hd_heads) + sd * D + cfg.hd_heads * 3 * (cfg.hd_head_dim ** 2)
            + D * (cfg.ep_k_dim + cfg.ep_v_dim + cfg.ep_k_dim) + cfg.ep_v_dim * D
            + 3 * D * cfg.static_mlp_hidden
            + N * D + R * D + (N + R) * V
        )
        fast_attn = (t * (t + 1) if executed else (t * (t + 1) // 2)) * (cfg.ep_k_dim + cfg.ep_v_dim)
        chunk_extra = (3 * nc * cfg.hd_heads * cs * cs * cfg.hd_head_dim) if executed else 0
        return t * per_tok + fast_attn + chunk_extra
    if arm == "llama":
        return t * (5 * (4 * 128 * 128 + 3 * 128 * 296) + 128 * 256) + 5 * 128 * t * (t + 1)
    if arm == "qwen4_mini":
        # B7 Fix: 3 GDN state matmuls per layer = 3 * 8 v-heads * 16^2 = 6,144 MACs/tok/layer (NOT 12,288!)
        fixed = (
            3 * (128 * 528 + 256 * 4 + 3 * (8 * 16 * 16))
            + 128 * 592
            + 9 * 2 * 512 * 16 + 8 * 512 * 4
            + 4 * 128 * (8 + 1 + 3 * 3 * 32)
            + 128 * 256
        )
        # Executed Qwen4Mini GDN (3 layers x 8 v-heads x 16 hd) chunk matmuls
        gdn_chunk_extra = (3 * 3 * nc * 8 * cs * cs * 16) if executed else 0
        if executed:
            idx = 96 * t * (t // 4)
            att = 2 * 128 * t * t
        else:
            idx = 96 * sum(i // 4 for i in range(1, t + 1))
            att = 2 * 128 * sum(min(64, i - i % 4) + i % 4 for i in range(1, t + 1))
        return t * fixed + gdn_chunk_extra + idx + att
    raise ValueError(f"Unknown arm: {arm}")
