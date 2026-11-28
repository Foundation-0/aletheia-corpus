"""Inbound EXP-Q95 pure-PyTorch CPU prototype for sililoop / SiliQwen / SiliGemma.

Implements the three inbound architectural pulls from Looped-Qwen3.8:
  1. ``(p_idx, rem_idx)`` scratchpad-vs-commit conditioning + continuous progress
     basis ``tau = (p - 1) / max(1, T - 2)`` + FP32 anchor RMS-matched
     ``WorkspaceEntry`` and ``CrossPassMixer`` (preserving sililoop Double-GS QR
     keep-subspace <= 1e-7 leak and Riccati rho_hat < 0.618034 contraction).
  2. Pre-folded ``PreFoldedHotSwapLinear`` (.copy_() CUDA-Graph-safe hot-swap
     with stale-slice zeroing and topology guard).
  3. One-sided ``</think>`` stopping-token KL guard (``lam_stop = 0.50``)
     preventing premature stopping collapse during CoT/brevity distillation.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Callable, Optional, Sequence

import torch
import torch.nn.functional as F
from torch import nn

PHI_INV: float = (math.sqrt(5.0) - 1.0) / 2.0
RICCATI_RHO_MAX: float = 0.618034


def require_cond(cond: bool, msg: str) -> None:
    """Fail-closed invariant check safe under ``python3 -O``."""
    if not cond:
        raise ValueError(msg)


def rms_match_fp32(src: torch.Tensor, ref: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
    """Match per-token RMS norm of ``src`` to ``ref`` in FP32."""
    sf = src.float()
    rf = ref.float()
    s_rms = torch.sqrt(torch.mean(sf * sf, dim=-1, keepdim=True) + float(eps))
    r_rms = torch.sqrt(torch.mean(rf * rf, dim=-1, keepdim=True) + float(eps))
    return sf * (r_rms / s_rms)


class StandardRMSNormFP32(nn.Module):
    """FP32 RMSNorm (eps=1e-5) for anchor and recurrent workspace normalization."""

    def __init__(self, hidden_size: int, eps: float = 1e-5) -> None:
        super().__init__()
        self.eps = float(eps)
        self.weight = nn.Parameter(torch.ones(int(hidden_size), dtype=torch.float32))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        xf = x.float()
        return xf * torch.rsqrt(torch.mean(xf * xf, dim=-1, keepdim=True) + self.eps) * self.weight


class PassRemWorkspaceEntry(nn.Module):
    """Zero-init anchor-grounded recurrent entry gate with ``(p_idx, rem_idx)`` & ``tau``.

    At pass ``p >= 1`` (``p_idx = p - 1``, ``rem_idx = T - 1 - p``):
      * ``rem_idx == 0`` marks the final commit pass; ``rem_idx > 0`` marks
        interior scratchpad passes.
      * Continuous progress ``tau = p_idx / max(1, T - 2)`` allows smooth
        extrapolation when ``T > T_train`` while clamping discrete slots cleanly.
    """

    def __init__(
        self,
        hidden_size: int,
        entry_rank: int = 128,
        max_extra_passes: int = 7,
        *,
        t_max_trained: Optional[int] = None,
        eps: float = 1e-5,
        seed: int = 1991,
    ) -> None:
        super().__init__()
        require_cond(hidden_size > 0 and entry_rank > 0 and max_extra_passes > 0, "Invalid WorkspaceEntry dims")
        self.hidden_size = int(hidden_size)
        self.entry_rank = min(int(entry_rank), self.hidden_size)
        self.max_extra_passes = int(max_extra_passes)
        self.t_max_trained = int(t_max_trained) if t_max_trained is not None else None

        self.norm_s = StandardRMSNormFP32(self.hidden_size, eps=eps)
        self.norm_a = StandardRMSNormFP32(self.hidden_size, eps=eps)

        g = torch.Generator().manual_seed(int(seed))
        self.entry_a = nn.Parameter(
            torch.randn(self.entry_rank, self.hidden_size * 2, generator=g, dtype=torch.float32)
            * (1.0 / math.sqrt(float(self.hidden_size * 2)))
        )
        self.entry_b = nn.Parameter(
            torch.randn(self.hidden_size, self.entry_rank, generator=g, dtype=torch.float32) * 1e-3
        )

        self.g_state_base = nn.Parameter(torch.zeros(self.hidden_size, dtype=torch.float32))
        self.g_mix_base = nn.Parameter(torch.zeros(self.hidden_size, dtype=torch.float32))
        self.g_state_pass = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))
        self.g_state_rem = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))
        self.g_mix_pass = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))
        self.g_mix_rem = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))
        # Continuous normalized depth basis tau in [0, 1] for T > T_train extrapolation
        self.g_state_tau = nn.Parameter(torch.zeros(self.hidden_size, dtype=torch.float32))
        self.g_mix_tau = nn.Parameter(torch.zeros(self.hidden_size, dtype=torch.float32))

    def _clamp_slot(self, idx: int) -> int:
        cap = self.max_extra_passes - 1
        if self.t_max_trained is not None and self.t_max_trained >= 2:
            cap = min(cap, self.t_max_trained - 2)
        return max(0, min(int(idx), cap))

    def compute_tau(self, p_idx: int, total_passes: int) -> float:
        """Normalized continuous depth coordinate ``tau``.

        - For ``total_passes <= 2``: sole extra pass ``p=1`` is the commit pass, so
          ``tau = 1.0`` (aligned with commit endpoints at ``T >= 3``).
        - For ``total_passes >= 3``: normalized by trained depth span
          ``max(1, ref_t - 2)`` where ``ref_t = t_max_trained`` (when ``>= 3``)
          else ``total_passes``, yielding ``[0, 1]`` in-horizon and ``> 1.0``
          extrapolation when ``T > T_train``.
        """
        t_tot = int(total_passes)
        if t_tot <= 2:
            return 1.0
        ref_t = self.t_max_trained if (self.t_max_trained is not None and self.t_max_trained >= 3) else t_tot
        return float(p_idx) / float(max(1, ref_t - 2))

    def forward(
        self,
        anchor: torch.Tensor,
        s_prev: torch.Tensor,
        *,
        p_idx: int,
        rem_idx: int,
        total_passes: int,
    ) -> torch.Tensor:
        af = anchor.float()
        sf = s_prev.float()
        ns = self.norm_s(sf)
        na = self.norm_a(af)
        s_hat = rms_match_fp32(ns, af, eps=1e-6)

        cat = torch.cat([ns, na], dim=-1)
        delta = (cat @ self.entry_a.t()) @ self.entry_b.t()

        pi = self._clamp_slot(p_idx)
        ri = self._clamp_slot(rem_idx)
        tau = self.compute_tau(p_idx, total_passes)

        gs = self.g_state_base + self.g_state_pass[pi] + self.g_state_rem[ri] + tau * self.g_state_tau
        gm = self.g_mix_base + self.g_mix_pass[pi] + self.g_mix_rem[ri] + tau * self.g_mix_tau
        out = af + torch.tanh(gs) * (s_hat - af) + gm * delta
        return out.to(anchor.dtype)


class PassRemCrossPassMixer(nn.Module):
    """Zero-init ``(p_idx, rem_idx)`` conditioned cross-pass residual mixer."""

    def __init__(
        self,
        hidden_size: int,
        mixer_rank: int = 128,
        max_extra_passes: int = 7,
        *,
        t_max_trained: Optional[int] = None,
        eps: float = 1e-5,
        seed: int = 1992,
    ) -> None:
        super().__init__()
        self.hidden_size = int(hidden_size)
        self.mixer_rank = min(int(mixer_rank), self.hidden_size)
        self.max_extra_passes = int(max_extra_passes)
        self.t_max_trained = int(t_max_trained) if t_max_trained is not None else None

        self.norm = StandardRMSNormFP32(self.hidden_size, eps=eps)
        g = torch.Generator().manual_seed(int(seed))
        self.mix_a = nn.Parameter(
            torch.randn(self.mixer_rank, self.hidden_size, generator=g, dtype=torch.float32)
            * (1.0 / math.sqrt(float(self.hidden_size)))
        )
        self.mix_b = nn.Parameter(
            torch.randn(self.hidden_size, self.mixer_rank, generator=g, dtype=torch.float32) * 1e-3
        )
        self.gamma = nn.Parameter(torch.zeros(self.hidden_size, dtype=torch.float32))
        self.delta_kappa = nn.Parameter(torch.zeros(self.hidden_size, dtype=torch.float32))
        self.gamma_pass = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))
        self.gamma_rem = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))
        self.dkappa_pass = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))
        self.dkappa_rem = nn.Parameter(torch.zeros(self.max_extra_passes, self.hidden_size, dtype=torch.float32))

    def _clamp_slot(self, idx: int) -> int:
        cap = self.max_extra_passes - 1
        if self.t_max_trained is not None and self.t_max_trained >= 2:
            cap = min(cap, self.t_max_trained - 2)
        return max(0, min(int(idx), cap))

    def forward(
        self,
        x: torch.Tensor,
        m_prev: torch.Tensor,
        *,
        p_idx: int,
        rem_idx: int,
    ) -> torch.Tensor:
        u = self.norm(m_prev.float())
        delta = (u @ self.mix_a.t()) @ self.mix_b.t()
        xf = x.float()
        pi = self._clamp_slot(p_idx)
        ri = self._clamp_slot(rem_idx)
        g = self.gamma + self.gamma_pass[pi] + self.gamma_rem[ri]
        dk = self.delta_kappa + self.dkappa_pass[pi] + self.dkappa_rem[ri]
        out = xf + dk * xf + g * delta
        return out.to(x.dtype)


class PreFoldedHotSwapLinear(nn.Module):
    """CUDA-Graph-safe pre-folded LoRA slice wrapper using in-place ``.copy_()`` updates."""

    @staticmethod
    def _validate_base_slices(
        base: nn.Module,
        slices: Sequence[tuple[int, int, torch.Tensor, torch.Tensor]],
    ) -> None:
        in_dim = getattr(base, "in_features", None)
        out_dim = getattr(base, "out_features", None)
        if (in_dim is None or out_dim is None) and hasattr(base, "weight") and isinstance(base.weight, torch.Tensor) and base.weight.ndim == 2:
            out_dim = int(base.weight.shape[0]) if out_dim is None else out_dim
            in_dim = int(base.weight.shape[1]) if in_dim is None else in_dim
        ranges: list[tuple[int, int]] = []
        seen: set[tuple[int, int]] = set()
        for start, end, a_t, b_eff_t in slices:
            s_i, e_i = int(start), int(end)
            require_cond(0 <= s_i < e_i, f"Invalid slice range ({s_i}, {e_i})")
            rng = (s_i, e_i)
            require_cond(rng not in seen, f"Duplicate slice range {rng}")
            seen.add(rng)
            ranges.append(rng)
            require_cond(a_t.ndim == 2 and b_eff_t.ndim == 2, "Slice tensors must be 2D")
            require_cond(a_t.shape[1] == b_eff_t.shape[0], "Slice LoRA rank mismatch")
            require_cond(
                b_eff_t.shape[1] == (e_i - s_i),
                f"Slice output width mismatch for {rng}: expected {e_i - s_i}, got {tuple(b_eff_t.shape)}",
            )
            if in_dim is not None:
                require_cond(
                    a_t.shape[0] == int(in_dim),
                    f"Slice input mismatch for {rng}: expected {in_dim}, got {tuple(a_t.shape)}",
                )
            if out_dim is not None:
                require_cond(e_i <= int(out_dim), f"Slice range {rng} exceeds base out_features={out_dim}")
        ranges.sort()
        for prev_r, cur_r in zip(ranges, ranges[1:]):
            require_cond(prev_r[1] <= cur_r[0], f"Overlapping slice ranges {prev_r} and {cur_r}")

    def __init__(
        self,
        base: nn.Module,
        slices: Sequence[tuple[int, int, torch.Tensor, torch.Tensor]],
    ) -> None:
        super().__init__()
        self._validate_base_slices(base, slices)
        self.base = base
        self._ranges: list[tuple[int, int]] = []
        for idx, (start, end, a_t, b_eff_t) in enumerate(slices):
            self._ranges.append((int(start), int(end)))
            self.register_buffer(f"a_t_{idx}", a_t.contiguous())
            self.register_buffer(f"b_t_{idx}", b_eff_t.contiguous())
        self._n_slices = len(self._ranges)

    @torch.no_grad()
    def zero_slices_(self) -> None:
        for idx in range(self._n_slices):
            getattr(self, f"a_t_{idx}").zero_()
            getattr(self, f"b_t_{idx}").zero_()

    @torch.no_grad()
    def update_slices_(
        self,
        slices: Sequence[tuple[int, int, torch.Tensor, torch.Tensor]],
    ) -> None:
        """Atomically validate ranges/shapes before zeroing stale slices and copying in-place."""
        range_map = {rng: idx for idx, rng in enumerate(self._ranges)}
        seen: set[tuple[int, int]] = set()
        for start, end, a_t, b_eff_t in slices:
            rng = (int(start), int(end))
            require_cond(rng not in seen, f"Duplicate slice range {rng} in update_slices_")
            seen.add(rng)
            require_cond(rng in range_map, f"Range {rng} missing from pre-allocated topology {self._ranges}")
            idx = range_map[rng]
            ba = getattr(self, f"a_t_{idx}")
            bb = getattr(self, f"b_t_{idx}")
            require_cond(
                tuple(ba.shape) == tuple(a_t.shape) and tuple(bb.shape) == tuple(b_eff_t.shape),
                f"Slice shape mismatch for {rng}",
            )

        self.zero_slices_()
        for start, end, a_t, b_eff_t in slices:
            idx = range_map[(int(start), int(end))]
            ba = getattr(self, f"a_t_{idx}")
            bb = getattr(self, f"b_t_{idx}")
            ba.copy_(a_t.to(device=ba.device, dtype=ba.dtype))
            bb.copy_(b_eff_t.to(device=bb.device, dtype=bb.dtype))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        out = self.base(x).clone()
        for idx, (start, end) in enumerate(self._ranges):
            a_t = getattr(self, f"a_t_{idx}")
            b_t = getattr(self, f"b_t_{idx}")
            delta = (x.float() @ a_t.float()) @ b_t.float()
            out[..., start:end] = out[..., start:end] + delta.to(out.dtype)
        return out


def orthonormalize_dgs_f64(columns: torch.Tensor) -> torch.Tensor:
    """Two-pass Modified Gram-Schmidt in FP64."""
    require_cond(columns.ndim == 2 and columns.shape[0] > 0 and columns.shape[1] >= columns.shape[0],
                 f"Invalid basis shape {tuple(columns.shape)}")
    cols = columns.to(torch.float64)
    q_list: list[torch.Tensor] = []
    for r in range(cols.shape[0]):
        v = cols[r].clone()
        for _ in range(2):
            for prev in q_list:
                v = v - torch.dot(prev, v) * prev
        norm = float(torch.linalg.vector_norm(v).item())
        require_cond(norm > 1e-12, "Rank-deficient basis column in Double-GS QR")
        q_list.append(v / norm)
    return torch.stack(q_list, dim=0)


def apply_dgs_riccati_bound(
    h_prev: torch.Tensor,
    h_cand: torch.Tensor,
    prev_delta: torch.Tensor,
    *,
    q_keep: Optional[torch.Tensor] = None,
    rho_guard: float = 0.58,
    contract_keep_scale: float = 1.0,
    max_leak: float = 1e-7,
) -> tuple[torch.Tensor, dict[str, Any]]:
    """Apply Double-GS QR orthogonal keep-subspace check + Riccati contraction < 0.618034."""
    require_cond(0.0 < rho_guard < RICCATI_RHO_MAX, f"rho_guard={rho_guard} must be in (0, {RICCATI_RHO_MAX})")
    delta = h_cand.to(torch.float64) - h_prev.to(torch.float64)
    leak = 0.0
    if q_keep is not None:
        q = q_keep.to(device=delta.device, dtype=torch.float64)
        delta_perp = delta
        for _ in range(2):
            delta_perp = delta_perp - (delta_perp @ q.t()) @ q
        delta_keep = delta - delta_perp
        p_norm = torch.linalg.vector_norm(delta_perp, dim=-1)
        proj_norm = torch.linalg.vector_norm(delta_perp @ q.t(), dim=-1)
        leak = float(torch.where(p_norm > 1e-12, proj_norm / p_norm.clamp_min(1e-12), torch.zeros_like(p_norm)).max().item())
        require_cond(leak <= max_leak, f"Subspace leak {leak:.3e} > {max_leak:.3e}")
        step = float(contract_keep_scale) * delta_keep + delta_perp
    else:
        step = delta

    n_prev = torch.linalg.vector_norm(prev_delta.to(torch.float64), dim=-1, keepdim=True)
    n_step = torch.linalg.vector_norm(step, dim=-1, keepdim=True)
    max_step = float(rho_guard) * n_prev
    need_damp = n_step > max_step
    damp_scale = torch.where(
        n_prev > 1e-12,
        max_step / n_step.clamp_min(1e-12),
        torch.zeros_like(n_step),
    )
    scale = torch.where(need_damp, damp_scale, torch.ones_like(n_step))
    final_step = step * scale
    n_final = torch.linalg.vector_norm(final_step, dim=-1, keepdim=True)
    rho_hat = float(torch.where(n_prev > 1e-12, n_final / n_prev.clamp_min(1e-12), torch.zeros_like(n_final)).max().item())
    require_cond(rho_hat < RICCATI_RHO_MAX, f"Contraction bound violated: rho_hat={rho_hat:.6f}")
    h_next = (h_prev.to(torch.float64) + final_step).to(h_cand.dtype)
    return h_next, {
        "rho_hat": rho_hat,
        "keep_subspace_leak": leak,
        "g3_bound": 1.0 + rho_hat + rho_hat * rho_hat,
        "damped": bool(need_damp.any().item()),
    }


def one_sided_stop_token_kl_guard(
    student_logits: torch.Tensor,
    ref_logits: torch.Tensor,
    *,
    stop_token_id: int,
    top_k: int = 128,
    lam_stop: float = 0.50,
) -> tuple[torch.Tensor, dict[str, float]]:
    """Compute sparse top-K + tail KL with one-sided ``</think>`` stopping-token penalty.

    Matches the one-sided squared hinge penalty ``lam_stop * max(0, log p_s(</think>) - log p_ref(</think>))^2``
    so brevity training cannot inflate ``</think>`` logit into premature CoT exit.
    """
    require_cond(student_logits.shape == ref_logits.shape and student_logits.ndim >= 2,
                 "student_logits and ref_logits must share shape [..., vocab]")
    vocab = student_logits.shape[-1]
    require_cond(0 <= int(stop_token_id) < vocab, f"stop_token_id={stop_token_id} out of range [0, {vocab})")
    require_cond(lam_stop >= 0.0 and top_k >= 1, "Invalid lam_stop or top_k")

    k_eff = min(int(top_k), vocab)
    s_f32 = student_logits.float()
    r_f32 = ref_logits.detach().float()

    r_lse = torch.logsumexp(r_f32, dim=-1, keepdim=True)
    r_lp_all = r_f32 - r_lse
    ref_top_lp, ref_idx = torch.topk(r_lp_all, k=k_eff, dim=-1)

    s_lse = torch.logsumexp(s_f32, dim=-1, keepdim=True)
    s_top_lp = torch.gather(s_f32, dim=-1, index=ref_idx) - s_lse

    p_top = torch.exp(ref_top_lp)
    kl_top = torch.sum(p_top * (ref_top_lp - s_top_lp), dim=-1)
    p_tail = torch.clamp(1.0 - torch.sum(p_top, dim=-1), min=1e-7)
    s_prob_sum = torch.clamp(torch.sum(torch.exp(s_top_lp), dim=-1), max=1.0 - 1e-7)
    q_tail = torch.clamp(1.0 - s_prob_sum, min=1e-7)
    kl_tail = p_tail * (torch.log(p_tail) - torch.log(q_tail))
    kl_loss = torch.mean(torch.clamp(kl_top + kl_tail, min=0.0))

    s_stop_lp = s_f32[..., int(stop_token_id)] - s_lse[..., 0]
    r_stop_lp = r_lp_all[..., int(stop_token_id)]
    excess = F.relu(s_stop_lp - r_stop_lp)
    stop_penalty = float(lam_stop) * torch.mean(excess * excess)
    total_loss = kl_loss + stop_penalty
    return total_loss, {
        "kl_loss": float(kl_loss.item()),
        "stop_penalty": float(stop_penalty.item()),
        "excess_mean": float(torch.mean(excess).item()),
        "active_frac": float((excess > 0.0).float().mean().item()),
    }


@dataclass(frozen=True)
class InboundProtoStats:
    passes_run: int
    max_rho_hat: float
    max_subspace_leak: float


def run_inbound_loop_proto(
    anchor: torch.Tensor,
    core_layer_fns: Sequence[Callable[[torch.Tensor], torch.Tensor]],
    workspace_entry: PassRemWorkspaceEntry,
    mixers: Sequence[PassRemCrossPassMixer],
    *,
    num_passes: int,
    q_keep: Optional[torch.Tensor] = None,
    rho_guard: float = 0.58,
) -> tuple[torch.Tensor, InboundProtoStats]:
    """Execute ``(p_idx, rem_idx)`` + RMS-matched ``WorkspaceEntry`` + Riccati-guarded loop."""
    require_cond(num_passes >= 1 and len(core_layer_fns) == len(mixers) and len(mixers) > 0,
                 "Invalid loop passes or layer/mixer mismatch")

    def _run_pass0(x_in: torch.Tensor) -> torch.Tensor:
        cur = x_in
        for fn in core_layer_fns:
            cur = fn(cur)
        return cur

    m_prev = _run_pass0(anchor)
    if num_passes == 1:
        return m_prev, InboundProtoStats(passes_run=1, max_rho_hat=0.0, max_subspace_leak=0.0)

    prev_before = m_prev
    max_rho = 0.0
    max_leak = 0.0
    for p in range(1, num_passes):
        p_idx = p - 1
        rem_idx = num_passes - 1 - p
        prev_delta = (m_prev - prev_before) if p >= 2 else None
        prev_before = m_prev

        x = workspace_entry(anchor, m_prev, p_idx=p_idx, rem_idx=rem_idx, total_passes=num_passes)
        for fn, mx in zip(core_layer_fns, mixers):
            x = mx(x, m_prev, p_idx=p_idx, rem_idx=rem_idx)
            x = fn(x)
        if p >= 3 and prev_delta is not None:
            x, r_stats = apply_dgs_riccati_bound(m_prev, x, prev_delta, q_keep=q_keep, rho_guard=rho_guard)
            max_rho = max(max_rho, r_stats["rho_hat"])
            max_leak = max(max_leak, r_stats["keep_subspace_leak"])
        m_prev = x

    return m_prev, InboundProtoStats(
        passes_run=num_passes,
        max_rho_hat=max_rho,
        max_subspace_leak=max_leak,
    )
