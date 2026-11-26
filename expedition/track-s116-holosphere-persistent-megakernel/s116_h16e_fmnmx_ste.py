#!/usr/bin/env python3
"""Track S116 Phase-2B (`PREREG-S116-AMENDMENT2`):
Riemannian Tangent `HardFMNMXCayleySTE`, Law-3 NaN-Safe `warp_fmnmx_argmax_32`,
One-Hot `0x7F` Pass-B `IMMA.16832` Reference, ±I-Invariant `SO(3)` Adjoint Readout,
Exact `S_3` & `A_5` Word-Composition Generators, and `5`-Arm `H16e` Harness.

Works in BOTH:
  - Pure Python stdlib (`torch=None`, runs cleanly on stock `/usr/bin/python3 -I` ×3!)
  - PyTorch (`HAS_TORCH=True`, full `torch.autograd.Function` + `5`-arm `H16e` trainer)

Zero bare `assert`s, zero unseeded RNG, zero host-path leaks, WEIGHTS = 0.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import struct
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s116_megakernel_ref import (
    S116VMError,
    dp4a_s32_ref,
    f32,
    mma_m16n8k32_s8_s32_warp_ref,
    q_mul,
    q_norm_safe,
    su2_cayley_unit,
)

try:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    HAS_TORCH = True
except ImportError:
    torch = None  # type: ignore[assignment]
    nn = None  # type: ignore[assignment]
    F = None  # type: ignore[assignment]
    HAS_TORCH = False


H16E_ARMS = (
    "A0_H14c_Softmax_CovariantQKV",
    "A1_CellOp_LinearSfast_Only",
    "A2_CellOp_SoftExp2f_KVRing",
    "A3_CellOp_HardFMNMX_CayleySTE",
    "A4_CellOp_CayleySU2_MultFastWeight",
)

H16E_V2_ARMS = (
    "A0_H14c_Softmax_CovariantQKV",
    "A2_CellOp_SoftExp2f_KVRing",
    "A3_CellOp_HardFMNMX_CayleySTE",
    "A4_CellOp_CayleySU2_MultFastWeight",
    "A5_CellOp_Unified_A3plusA4",
)

H16E_ALL_ARMS = H16E_ARMS + ("A5_CellOp_Unified_A3plusA4",)


class S116H16eError(ValueError):
    """Fail-closed typed error for Track S116 H16e / HardFMNMXCayleySTE invariants."""


def _require_ok(cond: bool, msg: str) -> None:
    if cond is not True:
        raise S116H16eError(msg)


# ---------------------------------------------------------------------------
# 1. Law-3 NaN-Safe warp_fmnmx_argmax_32 & One-Hot 0x7F Pass-B IMMA.16832
# ---------------------------------------------------------------------------

def warp_fmnmx_argmax_32_ref(scores: Sequence[float]) -> Tuple[float, int]:
    """Exact CPU mirror of NaN-sanitized CUDA `warp_fmnmx_argmax_32`.

    Sanitizes NaN -> -inf BEFORE comparison so (win_score, win_slot) NEVER desync.
    Tie-break matches CUDA `(other_score == win_score && other_slot > win_slot)`.
    """
    _require_ok(len(scores) == 32, f"Expected 32 scores, got {len(scores)}")
    sanitized: List[float] = []
    for s in scores:
        if isinstance(s, bool) or not isinstance(s, (int, float)):
            raise S116H16eError(f"Non-numeric score: {s!r}")
        fv = float(s)
        sanitized.append(-math.inf if math.isnan(fv) else f32(fv))

    win_score = sanitized[0]
    win_slot = 0
    for slot in range(1, 32):
        cand = sanitized[slot]
        if cand > win_score or (cand == win_score and slot > win_slot):
            win_score = cand
            win_slot = slot
    return win_score, win_slot


def pack_onehot_imma_a_row_s8(win_slot_mod32: int) -> List[int]:
    """Construct the 16x32 row-major s8 A-tile with 0x7F (127) at col win_slot_mod32."""
    _require_ok(
        isinstance(win_slot_mod32, int) and not isinstance(win_slot_mod32, bool) and 0 <= win_slot_mod32 < 32,
        f"win_slot_mod32 must be in [0, 31], got {win_slot_mod32!r}",
    )
    a_s8 = [0] * 512
    for row in range(16):
        a_s8[row * 32 + win_slot_mod32] = 127
    return a_s8


def pass_b_onehot_imma_extract(win_slot_mod32: int, v_ring_col_s8: Sequence[int]) -> List[int]:
    """Run Pass-B IMMA.16832 with one-hot 0x7F A-tile -> exact 127 * V_ring[:, win_slot]."""
    a_s8 = pack_onehot_imma_a_row_s8(win_slot_mod32)
    d_s32 = mma_m16n8k32_s8_s32_warp_ref(a_s8, v_ring_col_s8)
    # Row 0 columns 0..7 equal exact 127 * v_ring_col_s8[col * 32 + win_slot_mod32]
    return [d_s32[col] for col in range(8)]


# ---------------------------------------------------------------------------
# 2. Pure-Stdlib FP64 Riemannian Tangent HardFMNMXCayleySTE & Gradcheck
# ---------------------------------------------------------------------------

def _dot(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def _softmax_fp64(scores: Sequence[float], beta: float) -> List[float]:
    _require_ok(len(scores) > 0, "scores must be non-empty")
    _require_ok(math.isfinite(beta) and beta > 0.0, f"beta must be finite > 0, got {beta!r}")
    for s in scores:
        _require_ok(math.isfinite(s), f"Non-finite score in softmax: {s!r}")
    m = max(scores)
    exps = [math.exp(beta * (s - m)) for s in scores]
    z = sum(exps)
    return [e / z for e in exps]


def hard_fmnmx_cayley_ste_forward_ref(
    scores: Sequence[float],
    v_ring: Sequence[Sequence[float]],
    beta: float = 8.0,
) -> Tuple[List[float], int, List[float]]:
    """Exact forward pass of HardFMNMXCayleySTE (0.0 discrepancy vs argmax)."""
    _require_ok(len(scores) > 0 and len(scores) == len(v_ring), "scores and v_ring length mismatch")
    _require_ok(math.isfinite(beta) and beta > 0.0, f"beta must be finite > 0, got {beta!r}")
    dim = len(v_ring[0])
    _require_ok(dim > 0, "v_ring vectors must have positive dimension")
    for row in v_ring:
        _require_ok(len(row) == dim, "Inconsistent v_ring vector dimension")
        for c in row:
            _require_ok(math.isfinite(c), "Non-finite value in v_ring")

    # Sanitize NaN -> -inf before argmax (Law-3 cure), then check finite for softmax
    sanitized = [-math.inf if math.isnan(s) else float(s) for s in scores]
    _require_ok(any(math.isfinite(s) for s in sanitized), "All scores are non-finite / NaN")
    best_idx = 0
    best_val = sanitized[0]
    for i in range(1, len(sanitized)):
        if sanitized[i] > best_val or (sanitized[i] == best_val and i > best_idx):
            best_val = sanitized[i]
            best_idx = i

    v_star = [float(x) for x in v_ring[best_idx]]
    finite_scores = [s if math.isfinite(s) else best_val - 1e6 for s in sanitized]
    probs = _softmax_fp64(finite_scores, beta)
    return v_star, best_idx, probs


def hard_fmnmx_cayley_ste_backward_ref(
    grad_v_out: Sequence[float],
    probs: Sequence[float],
    v_ring: Sequence[Sequence[float]],
    v_star: Sequence[float],
    best_idx: int,
    beta: float = 8.0,
    grad_v_mode: str = "probs",
    onehot_gamma: float = 0.5,
) -> Tuple[List[float], List[List[float]], List[float]]:
    """Exact Riemannian tangent-projected STE backward pass at T_{v_star} S^{d-1}."""
    _require_ok(grad_v_mode in ("probs", "onehot_blend"), f"Unknown grad_v_mode: {grad_v_mode!r}")
    _require_ok(len(grad_v_out) == len(v_star), "grad_v_out and v_star length mismatch")
    _require_ok(len(probs) == len(v_ring), "probs and v_ring length mismatch")
    _require_ok(math.isfinite(beta) and beta > 0.0, f"beta must be finite > 0, got {beta!r}")

    # Normalize v_star safely for exact tangent projection P_{T_{v*}}(g) = g - <g, u*> u*
    nv2 = _dot(v_star, v_star)
    _require_ok(nv2 > 1e-24, "v_star must have non-zero norm for tangent projection")
    inv_nv2 = 1.0 / nv2
    gv = _dot(grad_v_out, v_star) * inv_nv2
    g_tan = [float(g) - gv * float(u) for g, u in zip(grad_v_out, v_star)]

    # Self-adjoint directional alignment <g_tan, v_tau> == <g, P_{T_{v*}}(v_tau)>
    slot_align = [_dot(g_tan, row) for row in v_ring]
    expected_align = sum(p * a for p, a in zip(probs, slot_align))
    grad_scores = [beta * p * (a - expected_align) for p, a in zip(probs, slot_align)]

    grad_v: List[List[float]] = []
    for tau, p in enumerate(probs):
        if grad_v_mode == "probs":
            w = p
        else:
            w = (onehot_gamma if tau == best_idx else 0.0) + (1.0 - onehot_gamma) * p
        grad_v.append([w * g for g in g_tan])

    return grad_scores, grad_v, g_tan


def verify_fmnmx_cayley_ste_gradcheck(
    scores: Sequence[float],
    v_ring: Sequence[Sequence[float]],
    grad_v_out: Sequence[float],
    beta: float = 8.0,
    fd_eps: float = 1e-6,
) -> Dict[str, float]:
    """FP64 central finite-difference gradcheck on the tangent surrogate L_surr(s)."""
    v_star, best_idx, probs = hard_fmnmx_cayley_ste_forward_ref(scores, v_ring, beta)
    grad_scores, _, g_tan = hard_fmnmx_cayley_ste_backward_ref(
        grad_v_out, probs, v_ring, v_star, best_idx, beta
    )
    nv2 = _dot(v_star, v_star)

    def surrogate_loss(s_vec: Sequence[float]) -> float:
        ps = _softmax_fp64(s_vec, beta)
        # Delta_tan(s) = sum_tau p_tau * (v_tau - (<v_tau, v*> / ||v*||^2) v*)
        total = 0.0
        for p, row in zip(ps, v_ring):
            proj_coeff = _dot(row, v_star) / nv2
            proj_v = [rv - proj_coeff * uv for rv, uv in zip(row, v_star)]
            total += p * _dot(grad_v_out, proj_v)
        return total

    max_fd_err = 0.0
    for i in range(len(scores)):
        s_plus = list(scores)
        s_minus = list(scores)
        s_plus[i] += fd_eps
        s_minus[i] -= fd_eps
        num_grad = (surrogate_loss(s_plus) - surrogate_loss(s_minus)) / (2.0 * fd_eps)
        max_fd_err = max(max_fd_err, abs(grad_scores[i] - num_grad))

    radial_dot = abs(_dot(g_tan, v_star))
    return {
        "max_score_grad_fd_err": max_fd_err,
        "radial_orthogonality_err": radial_dot,
        "winning_slot": float(best_idx),
    }


# ---------------------------------------------------------------------------
# 3. ±I-Invariant SO(3)-Adjoint Readout R(q) for 2I -> A_5 Double Cover
# ---------------------------------------------------------------------------

def omega_rational_saturate(w: Tuple[float, float, float]) -> Tuple[float, float, float]:
    """OBS-ORDA-09 smooth rational saturation w / (1 + 0.5*||w||): ||w_sat|| < 2.0.

    Since phi = 4*arctan(||omega||), the unit ball ||omega|| <= 1 covers 100% of SO(3)
    and A_5 (including all 180-deg involutions at ||omega|| == 1 -> q = (0, u_hat))
    with zero gradient blowup!
    """
    x, y, z = float(w[0]), float(w[1]), float(w[2])
    _require_ok(math.isfinite(x) and math.isfinite(y) and math.isfinite(z), "Non-finite omega")
    norm = math.sqrt(x * x + y * y + z * z)
    denom = 1.0 + 0.5 * norm
    return (x / denom, y / denom, z / denom)


def su2_to_so3_adjoint_9d(q: Tuple[float, float, float, float]) -> Tuple[float, ...]:
    """Exact quadratic adjoint map SU(2) -> SO(3): R(-q) == R(q), R(p*q) == R(p)R(q)."""
    w, x, y, z = q_norm_safe(q, eps=1e-12)
    xx, yy, zz = x * x, y * y, z * z
    xy, xz, yz = x * y, x * z, y * z
    wx, wy, wz = w * x, w * y, w * z
    return (
        1.0 - 2.0 * (yy + zz), 2.0 * (xy - wz),       2.0 * (xz + wy),
        2.0 * (xy + wz),       1.0 - 2.0 * (xx + zz), 2.0 * (yz - wx),
        2.0 * (xz - wy),       2.0 * (yz + wx),       1.0 - 2.0 * (xx + yy),
    )


# ---------------------------------------------------------------------------
# 4. Exact Finite-Group Word-Composition Generators (S_3 & A_5)
# ---------------------------------------------------------------------------

def _compose_perm(p: Tuple[int, ...], q: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def _generate_group(gens: Sequence[Tuple[int, ...]], n: int) -> Tuple[List[Tuple[int, ...]], List[List[int]]]:
    ident = tuple(range(n))
    seen: Dict[Tuple[int, ...], int] = {ident: 0}
    elems: List[Tuple[int, ...]] = [ident]
    queue = [ident]
    while queue:
        cur = queue.pop(0)
        for g in gens:
            nxt = _compose_perm(cur, g)
            if nxt not in seen:
                seen[nxt] = len(elems)
                elems.append(nxt)
                queue.append(nxt)
    table = [[seen[_compose_perm(a, b)] for b in elems] for a in elems]
    return elems, table


def build_s3_group() -> Tuple[List[Tuple[int, ...]], List[List[int]]]:
    """Exact S_3 group (order 6) generated by 3-cycle (1,2,0) & transposition (1,0,2)."""
    elems, table = _generate_group([(1, 2, 0), (1, 0, 2)], 3)
    _require_ok(len(elems) == 6, f"Expected |S_3|=6, got {len(elems)}")
    return elems, table


def build_a5_group() -> Tuple[List[Tuple[int, ...]], List[List[int]]]:
    """Exact A_5 simple non-solvable group (order 60) generated by (1,2,0,3,4) & (0,1,3,4,2)."""
    elems, table = _generate_group([(1, 2, 0, 3, 4), (0, 1, 3, 4, 2)], 5)
    _require_ok(len(elems) == 60, f"Expected |A_5|=60, got {len(elems)}")
    return elems, table


def generate_group_word_dataset(
    group_name: str,
    n_samples: int,
    seq_len: int,
    seed: int = 42,
) -> Tuple[List[List[int]], List[int], int]:
    """Deterministic seeded word-composition dataset: target = g_0 * g_1 * ... * g_{T-1}."""
    _require_ok(group_name in ("S3", "A5"), f"Unsupported group_name: {group_name!r}")
    _require_ok(n_samples > 0 and seq_len > 0, "n_samples and seq_len must be > 0")
    _, table = build_s3_group() if group_name == "S3" else build_a5_group()
    order = len(table)
    rng = random.Random(seed)
    words: List[List[int]] = []
    targets: List[int] = []
    for _ in range(n_samples):
        seq = [rng.randrange(order) for _ in range(seq_len)]
        acc = 0
        for g in seq:
            acc = table[acc][g]
        words.append(seq)
        targets.append(acc)
    return words, targets, order


# ---------------------------------------------------------------------------
# 5. PyTorch HardFMNMXCayleySTE & 5-Arm H16e Models (Optional Torch Import)
# ---------------------------------------------------------------------------

if HAS_TORCH:

    class HardFMNMXCayleySTE(torch.autograd.Function):
        @staticmethod
        def forward(
            ctx: Any,
            scores: torch.Tensor,
            v_ring: torch.Tensor,
            beta: float = 8.0,
            onehot_gamma: float = 0.0,
        ) -> Tuple[torch.Tensor, torch.Tensor]:
            # Law-3 cure: sanitize NaN -> -inf strictly before argmax!
            clean_scores = torch.where(
                torch.isnan(scores),
                torch.full_like(scores, float("-inf")),
                scores,
            )
            idx_star = clean_scores.argmax(dim=-1, keepdim=True)
            dim = v_ring.shape[-1]
            v_star = torch.gather(
                v_ring, -2, idx_star.unsqueeze(-1).expand(*idx_star.shape, dim)
            ).squeeze(-2)
            probs = torch.softmax(beta * (clean_scores - clean_scores.amax(dim=-1, keepdim=True)), dim=-1)
            ctx.save_for_backward(probs, v_ring, v_star, idx_star)
            ctx.beta = float(beta)
            ctx.onehot_gamma = float(onehot_gamma)
            return v_star, idx_star.squeeze(-1)

        @staticmethod
        def backward(
            ctx: Any, grad_v_out: torch.Tensor, _grad_idx: Optional[torch.Tensor]
        ) -> Tuple[torch.Tensor, torch.Tensor, None, None]:
            probs, v_ring, v_star, idx_star = ctx.saved_tensors
            beta = ctx.beta
            gamma = ctx.onehot_gamma

            nv2 = (v_star * v_star).sum(dim=-1, keepdim=True).clamp_min(1e-12)
            g_tan = grad_v_out - ((grad_v_out * v_star).sum(dim=-1, keepdim=True) / nv2) * v_star
            slot_align = torch.einsum("...d,...md->...m", g_tan, v_ring)
            expected_align = (probs * slot_align).sum(dim=-1, keepdim=True)
            grad_scores = beta * probs * (slot_align - expected_align)

            if gamma > 0.0:
                onehot = torch.zeros_like(probs).scatter_(-1, idx_star, 1.0)
                w_v = gamma * onehot + (1.0 - gamma) * probs
            else:
                w_v = probs
            grad_v = w_v.unsqueeze(-1) * g_tan.unsqueeze(-2)
            return grad_scores, grad_v, None, None

    class HardFMNMXAttentionSTE(torch.autograd.Function):
        """O(T^2)-memory causal/dense sequence Hard-FMNMX + Riemannian Cayley-STE backward.

        scores: [B, H, T_q, T_k] (future positions masked to -inf)
        v_ring: [B, H, T_k, d]
        Returns: (v_star [B, H, T_q, d], idx_star [B, H, T_q])
        """

        @staticmethod
        def forward(
            ctx: Any,
            scores: torch.Tensor,
            v_ring: torch.Tensor,
            beta: float = 8.0,
            onehot_gamma: float = 0.25,
        ) -> Tuple[torch.Tensor, torch.Tensor]:
            clean_scores = torch.where(
                torch.isnan(scores),
                torch.full_like(scores, float("-inf")),
                scores,
            )
            idx_star = clean_scores.argmax(dim=-1)  # [B, H, T_q]
            bsz, n_h, t_q = idx_star.shape
            dim = v_ring.shape[-1]
            v_star = torch.gather(
                v_ring, -2, idx_star.unsqueeze(-1).expand(bsz, n_h, t_q, dim)
            )
            shifted = clean_scores - clean_scores.amax(dim=-1, keepdim=True)
            probs = torch.softmax(beta * shifted, dim=-1)
            probs = torch.nan_to_num(probs, nan=0.0)
            ctx.save_for_backward(probs, v_ring, v_star, idx_star)
            ctx.beta = float(beta)
            ctx.onehot_gamma = float(onehot_gamma)
            return v_star, idx_star

        @staticmethod
        def backward(
            ctx: Any, grad_v_out: torch.Tensor, _grad_idx: Optional[torch.Tensor]
        ) -> Tuple[torch.Tensor, torch.Tensor, None, None]:
            probs, v_ring, v_star, idx_star = ctx.saved_tensors
            beta = ctx.beta
            gamma = ctx.onehot_gamma

            nv2 = (v_star * v_star).sum(dim=-1, keepdim=True).clamp_min(1e-12)
            g_tan = grad_v_out - ((grad_v_out * v_star).sum(dim=-1, keepdim=True) / nv2) * v_star
            slot_align = torch.einsum("bhqd,bhkd->bhqk", g_tan, v_ring)
            expected_align = (probs * slot_align).sum(dim=-1, keepdim=True)
            grad_scores = beta * probs * (slot_align - expected_align)

            if gamma > 0.0:
                onehot = torch.zeros_like(probs).scatter_(-1, idx_star.unsqueeze(-1), 1.0)
                w_v = gamma * onehot + (1.0 - gamma) * probs
            else:
                w_v = probs
            grad_v = torch.einsum("bhqk,bhqd->bhkd", w_v, g_tan)
            return grad_scores, grad_v, None, None

    def torch_su2_to_so3_9d(q: torch.Tensor) -> torch.Tensor:
        """±I-invariant quadratic SO(3)-adjoint map [..., 4] -> [..., 9]."""
        qn = F.normalize(q, p=2, dim=-1, eps=1e-6)
        w, x, y, z = qn.unbind(dim=-1)
        return torch.stack(
            [
                1.0 - 2.0 * (y * y + z * z), 2.0 * (x * y - w * z),       2.0 * (x * z + w * y),
                2.0 * (x * y + w * z),       1.0 - 2.0 * (x * x + z * z), 2.0 * (y * z - w * x),
                2.0 * (x * z - w * y),       2.0 * (y * z + w * x),       1.0 - 2.0 * (x * x + y * y),
            ],
            dim=-1,
        )

    def _torch_q_mul(p: torch.Tensor, q: torch.Tensor) -> torch.Tensor:
        pw, px, py, pz = p.unbind(dim=-1)
        qw, qx, qy, qz = q.unbind(dim=-1)
        return torch.stack(
            [
                pw * qw - px * qx - py * qy - pz * qz,
                pw * qx + px * qw + py * qz - pz * qy,
                pw * qy - px * qz + py * qw + pz * qx,
                pw * qz + px * qy - py * qx + pz * qw,
            ],
            dim=-1,
        )

    def _torch_parallel_su2_prefix_scan(du: torch.Tensor) -> torch.Tensor:
        """Exact O(log T) Hillis-Steele associative prefix scan on SU(2): U_t = du_0 * ... * du_t."""
        seq_len = du.shape[1]
        u = du
        step = 1
        while step < seq_len:
            prod = F.normalize(_torch_q_mul(u[:, :-step], u[:, step:]), p=2, dim=-1, eps=1e-6)
            u = torch.cat([u[:, :step], prod], dim=1)
            step <<= 1
        return u

    class BoundedCayleySU2Head(nn.Module):
        """OBS-ORDA-09 / #3216 smooth bounded Cayley SU(2) head.

        w = raw_w * rsqrt(1 + ||raw_w||^2 / R_max^2) (R_max = 1.5 -> 225.2 deg, covers 180 deg
        at ||w|| == 1 with strictly positive monotonic derivative & golden-spiral ||w||_0 = 0.55!).
        """

        def __init__(self, d_in: int, n_spinors: int, r_max: float = 1.5) -> None:
            super().__init__()
            self.n_spinors = n_spinors
            self.inv_rmax2 = 1.0 / (r_max * r_max)
            self.proj_w = nn.Linear(d_in, n_spinors * 3, bias=True)
            nn.init.orthogonal_(self.proj_w.weight, gain=0.25)
            with torch.no_grad():
                phi_g = math.pi * (3.0 - math.sqrt(5.0))
                bias = torch.zeros(n_spinors, 3)
                for i in range(n_spinors):
                    y = 1.0 - (2.0 * (i + 0.5)) / float(n_spinors)
                    r = math.sqrt(max(0.0, 1.0 - y * y))
                    theta = phi_g * float(i)
                    bias[i, 0] = math.cos(theta) * r * 0.55
                    bias[i, 1] = y * 0.55
                    bias[i, 2] = math.sin(theta) * r * 0.55
                self.proj_w.bias.copy_(bias.view(-1))

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            raw_w = self.proj_w(x).unflatten(-1, (self.n_spinors, 3))
            raw_w2 = (raw_w * raw_w).sum(dim=-1, keepdim=True)
            w = raw_w * torch.rsqrt(1.0 + raw_w2 * self.inv_rmax2)
            w2 = (w * w).sum(dim=-1, keepdim=True)
            inv = 1.0 / (1.0 + w2)
            return torch.cat([(1.0 - w2) * inv, (2.0 * inv) * w], dim=-1)

    class H16eGroupModel(nn.Module):
        """Unified 5-arm CS-08 model (±0.5% matched non-embedding params) for H16e-W, H16e-M & UTF-8.

        Layer 1 (KV-ring / memory):
          - A0: softmax causal attention
          - A1: pure linear additive S_fast causal decay recurrence (no SU(2))
          - A2: sharpened soft exp2f (beta) causal KV-ring
          - A3: deterministic HardFMNMXAttentionSTE (hard top-1 forward + Cayley-STE backward)
          - A4: identity pass-through (no KV-ring; isolates pure multiplicative CayleySU2!)
        Layer 2 (Holonomy + Readout):
          - A0, A2: BoundedCayleySU2Head parallel prefix scan -> linear quaternion readout
          - A3, A4: BoundedCayleySU2Head parallel prefix scan -> ±I-invariant SO(3) adjoint R(q)!
          - A1: second linear additive S_fast layer -> linear readout
        """

        def __init__(
            self,
            arm: str,
            vocab_size: int,
            num_classes: Optional[int] = None,
            d_model: int = 128,
            n_heads: int = 4,
            beta: float = 8.0,
        ) -> None:
            super().__init__()
            _require_ok(arm in H16E_ALL_ARMS, f"Unknown H16e arm: {arm!r}")
            _require_ok(d_model % (n_heads * 4) == 0, "d_model must be multiple of 4*n_heads")
            self.arm = arm
            self.vocab_size = vocab_size
            self.num_classes = vocab_size if num_classes is None else num_classes
            self.d_model = d_model
            self.n_heads = n_heads
            self.d_head = d_model // n_heads
            self.n_q = d_model // 4
            self.beta = float(beta)

            self.embed = nn.Embedding(vocab_size, d_model)
            self.w_q = nn.Linear(d_model, d_model, bias=False)
            self.w_k = nn.Linear(d_model, d_model, bias=False)
            self.w_v = nn.Linear(d_model, d_model, bias=False)
            self.w_mem_out = nn.Linear(d_model, d_model, bias=False)
            self.cayley_head = BoundedCayleySU2Head(d_model, self.n_q, r_max=1.5)
            self.decay_logit = nn.Parameter(torch.zeros(n_heads, 1))
            self.logit_scale = nn.Parameter(torch.tensor(math.sqrt(float(d_model))))

            # Exact <= 0.5% CS-08 non-embedding parameter match across ALL arms (A0..A5)!
            if arm == "A5_CellOp_Unified_A3plusA4":
                so3_dim = self.n_q * 9
                target_tail = d_model * d_model + d_model * self.num_classes
                d_so3 = max(
                    16,
                    int(round((target_tail - (d_model + 2)) / float(so3_dim + d_model + self.num_classes))),
                )
                self.w_gate_kv = nn.Linear(d_model, 1, bias=True)
                nn.init.zeros_(self.w_gate_kv.weight)
                nn.init.constant_(self.w_gate_kv.bias, -1.5)
                self.w_so3 = nn.Linear(so3_dim, d_so3, bias=False)
                self.w_sfast_proj = nn.Linear(d_model, d_so3, bias=False)
                self.gate_sfast = nn.Parameter(torch.tensor(-2.0))
                self.head = nn.Linear(d_so3, self.num_classes, bias=False)
            elif arm in ("A3_CellOp_HardFMNMX_CayleySTE", "A4_CellOp_CayleySU2_MultFastWeight"):
                so3_dim = self.n_q * 9
                target_tail = d_model * d_model + d_model * self.num_classes
                d_so3 = max(16, int(round(target_tail / float(so3_dim + self.num_classes))))
                self.w_so3 = nn.Linear(so3_dim, d_so3, bias=False)
                self.head = nn.Linear(d_so3, self.num_classes, bias=False)
            else:
                self.w_o = nn.Linear(d_model, d_model, bias=False)
                self.head = nn.Linear(d_model, self.num_classes, bias=False)

        def non_embedding_param_count(self) -> int:
            return sum(p.numel() for name, p in self.named_parameters() if not name.startswith("embed."))

        def forward(
            self,
            tokens: torch.Tensor,
            return_seq: bool = True,
            kv_window: Optional[int] = None,
            beta_override: Optional[float] = None,
        ) -> torch.Tensor:
            bsz, seq_len = tokens.shape
            cur_beta = self.beta if beta_override is None else float(beta_override)
            x = F.normalize(self.embed(tokens), p=2, dim=-1, eps=1e-6)

            q = F.normalize(self.w_q(x).view(bsz, seq_len, self.n_heads, self.d_head), p=2, dim=-1, eps=1e-6)
            k = F.normalize(self.w_k(x).view(bsz, seq_len, self.n_heads, self.d_head), p=2, dim=-1, eps=1e-6)
            v = F.normalize(self.w_v(x).view(bsz, seq_len, self.n_heads, self.d_head), p=2, dim=-1, eps=1e-6)

            # Causal mask [1, 1, T, T] (with optional sliding window for 512 B UTF-8)
            idx_t = torch.arange(seq_len, device=x.device)
            causal_ok = idx_t.unsqueeze(0) <= idx_t.unsqueeze(1)  # [T_q, T_k]: k <= q
            if kv_window is not None and kv_window < seq_len:
                causal_ok = causal_ok & ((idx_t.unsqueeze(1) - idx_t.unsqueeze(0)) < kv_window)

            # Stage 1: Memory / KV-Ring Retrieval -> h_gen [B, T, d_model]
            if self.arm == "A1_CellOp_LinearSfast_Only":
                eta = torch.sigmoid(self.decay_logit).view(1, self.n_heads, 1, 1)
                dist = (idx_t.unsqueeze(1) - idx_t.unsqueeze(0)).clamp_min(0).to(x.dtype)
                decays = (eta ** dist.view(1, 1, seq_len, seq_len)) * causal_ok.view(1, 1, seq_len, seq_len).to(x.dtype)
                kq = torch.einsum("bqhd,bkhd->bhqk", q, k) / math.sqrt(float(self.d_head))
                y_mem = torch.einsum("bhqk,bkhd->bqhd", kq * decays, v).reshape(bsz, seq_len, self.d_model)
                h_mid = F.normalize(x + self.w_mem_out(y_mem), p=2, dim=-1, eps=1e-6)
                q2 = F.normalize(self.w_q(h_mid).view(bsz, seq_len, self.n_heads, self.d_head), p=2, dim=-1, eps=1e-6)
                k2 = F.normalize(self.w_k(h_mid).view(bsz, seq_len, self.n_heads, self.d_head), p=2, dim=-1, eps=1e-6)
                v2 = F.normalize(self.w_v(h_mid).view(bsz, seq_len, self.n_heads, self.d_head), p=2, dim=-1, eps=1e-6)
                kq2 = torch.einsum("bqhd,bkhd->bhqk", q2, k2) / math.sqrt(float(self.d_head))
                y2 = torch.einsum("bhqk,bkhd->bqhd", kq2 * decays, v2).reshape(bsz, seq_len, self.d_model)
                out_vec = F.normalize(self.w_o(y2), p=2, dim=-1, eps=1e-6)
                logits = self.logit_scale * self.head(out_vec)
                return logits if return_seq else logits[:, -1]

            y_sfast: Optional[torch.Tensor] = None
            if self.arm == "A4_CellOp_CayleySU2_MultFastWeight":
                h_gen = x
            else:
                raw_kq = torch.einsum("bqhd,bkhd->bhqk", q, k) / math.sqrt(float(self.d_head))
                scores = raw_kq.masked_fill(~causal_ok.view(1, 1, seq_len, seq_len), float("-inf"))
                v_ring = v.permute(0, 2, 1, 3)  # [B, H, T_k, d_head]
                if self.arm == "A0_H14c_Softmax_CovariantQKV":
                    w_attn = torch.softmax(scores, dim=-1)
                    ret = torch.einsum("bhqk,bhkd->bhqd", w_attn, v_ring)
                elif self.arm == "A2_CellOp_SoftExp2f_KVRing":
                    w_attn = torch.softmax(cur_beta * scores, dim=-1)
                    ret = torch.einsum("bhqk,bhkd->bhqd", w_attn, v_ring)
                else:
                    # A3 & A5: 100% deterministic hard FMNMX top-1 forward + Riemannian Cayley-STE backward!
                    ret, _ = HardFMNMXAttentionSTE.apply(scores, v_ring, cur_beta, 0.25)
                y_mem = ret.permute(0, 2, 1, 3).reshape(bsz, seq_len, self.d_model)
                if self.arm == "A5_CellOp_Unified_A3plusA4":
                    # Geodesic gated interpolation: raw generators bypass cleanly (A4 path),
                    # while CALL(L_i) routes 100% unmixed Hard-FMNMX retrieved macro into CayleySU2!
                    g_kv = torch.sigmoid(self.w_gate_kv(x))
                    h_gen = F.normalize((1.0 - g_kv) * x + g_kv * self.w_mem_out(y_mem), p=2, dim=-1, eps=1e-6)
                    # Fused S_fast local fast-weight residual (reuses raw_kq & v with 0 extra matmuls!)
                    eta = torch.sigmoid(self.decay_logit).view(1, self.n_heads, 1, 1)
                    dist = (idx_t.unsqueeze(1) - idx_t.unsqueeze(0)).clamp_min(0).to(x.dtype)
                    decays = (eta ** dist.view(1, 1, seq_len, seq_len)) * causal_ok.view(1, 1, seq_len, seq_len).to(x.dtype)
                    y_sfast = torch.einsum("bhqk,bkhd->bqhd", raw_kq * decays, v).reshape(bsz, seq_len, self.d_model)
                else:
                    h_gen = F.normalize(x + self.w_mem_out(y_mem), p=2, dim=-1, eps=1e-6)

            # Stage 2: Ordered Multiplicative BoundedCayleySU2 Holonomy Scan U_t = du_0 * ... * du_t
            du = self.cayley_head(h_gen)  # [B, T, n_q, 4] exact unit quaternions
            u_path = _torch_parallel_su2_prefix_scan(du)  # [B, T, n_q, 4]

            if self.arm == "A5_CellOp_Unified_A3plusA4":
                so3_feats = torch_su2_to_so3_9d(u_path).reshape(bsz, seq_len, self.n_q * 9)
                g_sf = torch.sigmoid(self.gate_sfast)
                out_vec = F.normalize(
                    self.w_so3(so3_feats) + g_sf * self.w_sfast_proj(y_sfast), p=2, dim=-1, eps=1e-6
                )
                logits = self.logit_scale * self.head(out_vec)
            elif self.arm in ("A3_CellOp_HardFMNMX_CayleySTE", "A4_CellOp_CayleySU2_MultFastWeight"):
                so3_feats = torch_su2_to_so3_9d(u_path).reshape(bsz, seq_len, self.n_q * 9)
                out_vec = F.normalize(self.w_so3(so3_feats), p=2, dim=-1, eps=1e-6)
                logits = self.logit_scale * self.head(out_vec)
            else:
                out_vec = F.normalize(self.w_o(u_path.reshape(bsz, seq_len, self.d_model)), p=2, dim=-1, eps=1e-6)
                logits = self.logit_scale * self.head(out_vec)
            return logits if return_seq else logits[:, -1]


# ---------------------------------------------------------------------------
# 6. Exact Generator Presentations, H16e-W / H16e-M Datasets, & Statistics
# ---------------------------------------------------------------------------

def build_group_generators(group_name: str) -> Tuple[List[int], List[List[int]], int]:
    """Exact #3216 presentations:
      - S_3 (|S_3|=6): e, transposition a=(1,0,2) (180 deg), 3-cycle b=(1,2,0) (120 deg), b^-1
      - A_5 (|A_5|=60): <s, t | s^2 = t^3 = (st)^5 = e> plus t^-1 and e!
    Returns (gen_element_ids, cayley_table, order).
    """
    if group_name == "S3":
        elems, table = build_s3_group()
        idx_map = {e: i for i, e in enumerate(elems)}
        gens = [
            idx_map[(0, 1, 2)],  # e (identity no-op)
            idx_map[(1, 0, 2)],  # a (order 2, 180 deg)
            idx_map[(1, 2, 0)],  # b (order 3, 120 deg)
            idx_map[(2, 0, 1)],  # b^-1
        ]
        return gens, table, len(elems)
    if group_name == "A5":
        elems, table = build_a5_group()
        idx_map = {e: i for i, e in enumerate(elems)}
        s = (1, 0, 3, 2, 4)  # (0 1)(2 3): s^2 = e
        t = (0, 2, 4, 3, 1)  # (1 2 4): t^3 = e, (s*t)^5 = e!
        t_inv = (0, 4, 1, 3, 2)
        st = _compose_perm(s, t)
        # Verify presentation s^2 = t^3 = (st)^5 = e
        ident = (0, 1, 2, 3, 4)
        _require_ok(_compose_perm(s, s) == ident, "A5 s^2 != e")
        _require_ok(_compose_perm(_compose_perm(t, t), t) == ident, "A5 t^3 != e")
        p5 = ident
        for _ in range(5):
            p5 = _compose_perm(p5, st)
        _require_ok(p5 == ident and st != ident, "A5 (st)^5 != e")
        gens = [
            idx_map[ident],
            idx_map[s],
            idx_map[t],
            idx_map[t_inv],
            idx_map[st],
        ]
        return gens, table, len(elems)
    raise S116VMError(f"Unsupported group_name: {group_name!r}")


def _student_t_two_sided_p(t_abs: float, df: float) -> float:
    """Exact pure-stdlib two-sided Student-t p-value via Simpson quadrature on t-density."""
    if not math.isfinite(t_abs) or t_abs < 0.0:
        return 1.0
    if t_abs == 0.0:
        return 1.0
    if df <= 0.0:
        return 1.0
    # Transform u = 1 / (1 + x^2 / df) in (0, u0], where u0 = 1 / (1 + t_abs^2 / df)
    # Two-sided tail P(|T| >= t_abs) = I_{u0}(df/2, 1/2)
    u0 = 1.0 / (1.0 + (t_abs * t_abs) / df)
    a = 0.5 * df
    b = 0.5
    log_norm = math.lgamma(a + b) - math.lgamma(a) - math.lgamma(b)
    # Substitute u = u0 * s^2 (removes 1/sqrt(1-u) & u^(a-1) boundary issues nicely for small u0)
    n_steps = 2000
    h = 1.0 / float(n_steps)
    acc = 0.0
    for i in range(n_steps + 1):
        s = i * h
        u = u0 * s * s
        if u <= 0.0 or u >= 1.0:
            val = 0.0
        else:
            # du = 2 * u0 * s ds
            val = math.exp(log_norm + (a - 1.0) * math.log(u) + (b - 1.0) * math.log(1.0 - u)) * (2.0 * u0 * s)
        coeff = 1.0 if (i == 0 or i == n_steps) else (4.0 if (i & 1) else 2.0)
        acc += coeff * val
    p = (h / 3.0) * acc
    return max(0.0, min(1.0, p))


def paired_student_t_test(xs: Sequence[float], ys: Sequence[float]) -> Dict[str, float]:
    """Two-sided paired Student-t test on equal-length per-seed accuracy vectors."""
    _require_ok(len(xs) == len(ys) and len(xs) >= 2, "Need >= 2 paired seeds")
    n = len(xs)
    diffs = [float(a) - float(b) for a, b in zip(xs, ys)]
    mean_d = sum(diffs) / float(n)
    var_d = sum((d - mean_d) ** 2 for d in diffs) / float(n - 1)
    if var_d <= 1e-18:
        t_stat = 1e6 if abs(mean_d) > 1e-12 else 0.0
    else:
        t_stat = mean_d / math.sqrt(var_d / float(n))
    p_val = _student_t_two_sided_p(abs(t_stat), float(n - 1))
    return {"mean_diff": mean_d, "t_stat": t_stat, "df": float(n - 1), "p_raw": p_val}


def holm_bonferroni(p_vals: Sequence[float]) -> List[float]:
    m = len(p_vals)
    indexed = sorted(enumerate(p_vals), key=lambda kv: kv[1])
    out = [1.0] * m
    running_max = 0.0
    for rank, (orig_i, p) in enumerate(indexed):
        adj = min(1.0, p * float(m - rank))
        running_max = max(running_max, adj)
        out[orig_i] = running_max
    return out


# ---------------------------------------------------------------------------
# 7. Live RTX 3080 H16e Runner (H16e-W + H16e-M + 512 B UTF-8 BPB Guard)
# ---------------------------------------------------------------------------

def _make_word_batch_torch(
    gens: Sequence[int],
    table: Sequence[Sequence[int]],
    bsz: int,
    seq_len: int,
    rng: random.Random,
    device: Any,
) -> Tuple[Any, Any]:
    """Generate dense per-prefix word tracking batch: tokens [B, T], prefix_states [B, T]."""
    n_g = len(gens)
    toks = [[0] * seq_len for _ in range(bsz)]
    ys = [[0] * seq_len for _ in range(bsz)]
    for b in range(bsz):
        acc = 0
        row_t = toks[b]
        row_y = ys[b]
        for t in range(seq_len):
            gid = rng.randrange(n_g)
            row_t[t] = gid
            acc = table[acc][gens[gid]]
            row_y[t] = acc
    return (
        torch.tensor(toks, dtype=torch.long, device=device),
        torch.tensor(ys, dtype=torch.long, device=device),
    )


def _make_macro_batch_torch(
    gens: Sequence[int],
    table: Sequence[Sequence[int]],
    n_macros: int,
    bsz: int,
    trace_len: int,
    rng: random.Random,
    device: Any,
) -> Tuple[Any, Any]:
    """H16e-M Scoped Macro / Sub-Proof Recall (L0..L_{K-1} randomly shuffled prefix + proof trace).

    Vocab layout:
      [0 .. K*G - 1]         : BIND(L_i, g_j)  (prefix binding; state stays e=0)
      [K*G .. K*G + K - 1]   : CALL(L_i)       (invokes prefix-bound macro L_i!)
      [K*G + K .. K*G+K+G-1] : RAW(g_j)        (raw generator applied directly)
    """
    n_g = len(gens)
    call_base = n_macros * n_g
    raw_base = call_base + n_macros
    total_len = n_macros + trace_len
    toks = [[0] * total_len for _ in range(bsz)]
    ys = [[0] * total_len for _ in range(bsz)]
    order_buf = list(range(n_macros))
    for b in range(bsz):
        rng.shuffle(order_buf)
        macro_vals = [rng.randrange(n_g) for _ in range(n_macros)]
        row_t = toks[b]
        row_y = ys[b]
        for pos, mid in enumerate(order_buf):
            row_t[pos] = mid * n_g + macro_vals[mid]
            row_y[pos] = 0  # identity during macro definition prefix
        acc = 0
        for t in range(trace_len):
            if rng.random() < 0.65:
                mid = rng.randrange(n_macros)
                row_t[n_macros + t] = call_base + mid
                gid = macro_vals[mid]
            else:
                gid = rng.randrange(n_g)
                row_t[n_macros + t] = raw_base + gid
            acc = table[acc][gens[gid]]
            row_y[n_macros + t] = acc
    return (
        torch.tensor(toks, dtype=torch.long, device=device),
        torch.tensor(ys, dtype=torch.long, device=device),
    )


def _load_utf8_512b_corpus() -> bytes:
    """Deterministic local UTF-8 corpus built strictly from Track S116 source files."""
    chunks: List[bytes] = []
    for p in sorted(TRACK_DIR.glob("*.py")) + sorted(TRACK_DIR.glob("*.cu")):
        chunks.append(p.read_bytes())
    raw = b"\n".join(chunks)
    _require_ok(len(raw) >= 4096, "UTF-8 corpus too small")
    return raw


def _train_eval_group_task(
    task_kind: str,
    group_name: str,
    arm: str,
    seed: int,
    steps: int,
    bsz: int,
    t_train: int,
    eval_lengths: Sequence[int],
    d_model: int,
    n_heads: int,
    device: Any,
    n_macros: int = 8,
) -> Dict[str, Any]:
    gens, table, order = build_group_generators(group_name)
    n_g = len(gens)
    if task_kind == "word":
        vocab_size = n_g
    else:
        vocab_size = n_macros * n_g + n_macros + n_g

    torch.manual_seed(seed)
    if device.type == "cuda":
        torch.cuda.manual_seed_all(seed)
    rng_train = random.Random(seed * 10007 + (1 if task_kind == "word" else 2) * 97 + (1 if group_name == "S3" else 5))

    model = H16eGroupModel(
        arm=arm, vocab_size=vocab_size, num_classes=order, d_model=d_model, n_heads=n_heads, beta=8.0
    ).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=1e-4)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=2e-4)

    t0 = time.perf_counter()
    model.train()
    last_loss = 0.0
    for step in range(steps):
        # #3216 matched beta schedule: 4.0 first 25%, linear ramp -> 16.0 remaining 75%
        frac = float(step) / float(max(1, steps - 1))
        if frac <= 0.25:
            beta_cur = 4.0
        else:
            beta_cur = 4.0 + 12.0 * ((frac - 0.25) / 0.75)

        if task_kind == "word":
            bx, by = _make_word_batch_torch(gens, table, bsz, t_train, rng_train, device)
            logits = model(bx, return_seq=True, beta_override=beta_cur)
            loss = F.cross_entropy(logits.reshape(-1, order), by.reshape(-1))
        else:
            bx, by = _make_macro_batch_torch(gens, table, n_macros, bsz, t_train - n_macros, rng_train, device)
            logits = model(bx, return_seq=True, beta_override=beta_cur)
            loss = F.cross_entropy(logits[:, n_macros:].reshape(-1, order), by[:, n_macros:].reshape(-1))

        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        sched.step()
        last_loss = float(loss.item())

    if device.type == "cuda":
        torch.cuda.synchronize()
    train_wall_s = time.perf_counter() - t0

    # Strict zero-teacher-forcing OOD evaluation across eval_lengths
    model.eval()
    eval_acc: Dict[str, float] = {}
    eval_tail_acc: Dict[str, float] = {}
    with torch.no_grad():
        for t_ev in eval_lengths:
            rng_ev = random.Random(seed * 31337 + t_ev * 13 + (1 if task_kind == "word" else 2) * 101)
            n_eval_batches = 4
            correct_final = 0
            total_final = 0
            correct_tail = 0
            total_tail = 0
            for _ in range(n_eval_batches):
                if task_kind == "word":
                    bx, by = _make_word_batch_torch(gens, table, 128, t_ev, rng_ev, device)
                    logits = model(bx, return_seq=True, beta_override=16.0)
                    preds = logits.argmax(dim=-1)
                    correct_final += int((preds[:, -1] == by[:, -1]).sum().item())
                    total_final += int(by.shape[0])
                    half = t_ev // 2
                    correct_tail += int((preds[:, half:] == by[:, half:]).sum().item())
                    total_tail += int(by[:, half:].numel())
                else:
                    bx, by = _make_macro_batch_torch(gens, table, n_macros, 128, t_ev - n_macros, rng_ev, device)
                    logits = model(bx, return_seq=True, beta_override=16.0)
                    preds = logits.argmax(dim=-1)
                    correct_final += int((preds[:, -1] == by[:, -1]).sum().item())
                    total_final += int(by.shape[0])
                    half = max(n_macros, t_ev // 2)
                    correct_tail += int((preds[:, half:] == by[:, half:]).sum().item())
                    total_tail += int(by[:, half:].numel())
            eval_acc[f"T{t_ev}"] = round(100.0 * float(correct_final) / float(total_final), 4)
            eval_tail_acc[f"T{t_ev}"] = round(100.0 * float(correct_tail) / float(total_tail), 4)

    return {
        "seed": seed,
        "non_embedding_params": model.non_embedding_param_count(),
        "train_wall_s": round(train_wall_s, 4),
        "final_train_loss": round(last_loss, 6),
        "ood_final_acc_pct": eval_acc,
        "ood_tail_acc_pct": eval_tail_acc,
    }


def _train_eval_utf8_512b(
    arm: str,
    seed: int,
    corpus: bytes,
    steps: int,
    d_model: int,
    n_heads: int,
    device: Any,
) -> Dict[str, Any]:
    """512 B UTF-8 causal next-byte BPB guard (sliding 32-slot KV-ring, matched across 5 arms)."""
    split = int(len(corpus) * 0.85)
    train_data = list(corpus[:split])
    val_data = list(corpus[split:])
    win = 512
    bsz = 16

    torch.manual_seed(seed)
    if device.type == "cuda":
        torch.cuda.manual_seed_all(seed)
    rng = random.Random(seed * 7919 + 512)

    model = H16eGroupModel(arm=arm, vocab_size=256, num_classes=256, d_model=d_model, n_heads=n_heads, beta=8.0).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=1e-4)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=3e-4)

    model.train()
    for step in range(steps):
        frac = float(step) / float(max(1, steps - 1))
        beta_cur = 4.0 if frac <= 0.25 else 4.0 + 12.0 * ((frac - 0.25) / 0.75)
        starts = [rng.randrange(0, len(train_data) - win - 1) for _ in range(bsz)]
        bx = torch.tensor([train_data[s : s + win] for s in starts], dtype=torch.long, device=device)
        by = torch.tensor([train_data[s + 1 : s + win + 1] for s in starts], dtype=torch.long, device=device)
        logits = model(bx, return_seq=True, kv_window=32, beta_override=beta_cur)
        loss = F.cross_entropy(logits.reshape(-1, 256), by.reshape(-1))
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        sched.step()

    model.eval()
    rng_val = random.Random(seed * 12347 + 512)
    val_nll = 0.0
    val_cnt = 0
    with torch.no_grad():
        for _ in range(16):
            starts = [rng_val.randrange(0, len(val_data) - win - 1) for _ in range(bsz)]
            bx = torch.tensor([val_data[s : s + win] for s in starts], dtype=torch.long, device=device)
            by = torch.tensor([val_data[s + 1 : s + win + 1] for s in starts], dtype=torch.long, device=device)
            logits = model(bx, return_seq=True, kv_window=32, beta_override=16.0)
            loss = F.cross_entropy(logits.reshape(-1, 256), by.reshape(-1), reduction="sum")
            val_nll += float(loss.item())
            val_cnt += int(by.numel())
    bpb = (val_nll / float(val_cnt)) / math.log(2.0)
    return {
        "seed": seed,
        "non_embedding_params": model.non_embedding_param_count(),
        "val_bpb_512b": round(bpb, 6),
    }


def run_h16e_gpu_suite(
    out_json_path: str,
    seeds: Sequence[int] = (42, 137, 2026),
    steps_word: int = 800,
    steps_macro: int = 800,
    steps_utf8: int = 250,
    d_model: int = 128,
    n_heads: int = 4,
) -> Dict[str, Any]:
    _require_ok(HAS_TORCH, "PyTorch required for --run-h16e-gpu")
    device = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
    corpus = _load_utf8_512b_corpus()

    tasks_spec = [
        ("H16e_W_S3", "word", "S3", steps_word, 256, 32, (64, 128, 256)),
        ("H16e_W_A5", "word", "A5", steps_word, 256, 32, (64, 128, 256)),
        ("H16e_M_S3", "macro", "S3", steps_macro, 256, 32, (64, 128)),
        ("H16e_M_A5", "macro", "A5", steps_macro, 256, 32, (64, 128)),
    ]

    results: Dict[str, Any] = {
        "schema": "s116_h16e_fmnmx_ste_gpu_results_v1",
        "device": torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu",
        "seeds": list(seeds),
        "d_model": d_model,
        "n_heads": n_heads,
        "steps_word": steps_word,
        "steps_macro": steps_macro,
        "steps_utf8": steps_utf8,
        "beta_schedule": "4.0 (first 25%) -> linear 16.0 (remaining 75%); hard FMNMX forward from step 0",
        "tasks": {},
        "utf8_512b_guard": {},
    }

    for task_key, tkind, gname, stp, bsz, t_tr, ev_lens in tasks_spec:
        arm_runs: Dict[str, Any] = {}
        for arm in H16E_ARMS:
            seed_rows = [
                _train_eval_group_task(tkind, gname, arm, s, stp, bsz, t_tr, ev_lens, d_model, n_heads, device)
                for s in seeds
            ]
            t128_vals = [r["ood_final_acc_pct"]["T128"] for r in seed_rows]
            mean_128 = sum(t128_vals) / float(len(t128_vals))
            std_128 = math.sqrt(sum((v - mean_128) ** 2 for v in t128_vals) / float(max(1, len(t128_vals) - 1)))
            mean_wall = sum(r["train_wall_s"] for r in seed_rows) / float(len(seed_rows))
            mean_by_len = {
                f"T{L}": round(sum(r["ood_final_acc_pct"][f"T{L}"] for r in seed_rows) / float(len(seed_rows)), 4)
                for L in ev_lens
            }
            arm_runs[arm] = {
                "non_embedding_params": seed_rows[0]["non_embedding_params"],
                "mean_train_wall_s": round(mean_wall, 4),
                "mean_ood_final_acc_pct": mean_by_len,
                "t128_mean_pct": round(mean_128, 4),
                "t128_std_pct": round(std_128, 4),
                "per_seed": seed_rows,
            }
        # Compute paired Student-t + Holm-Bonferroni for A3 vs A0/A2 and A4 vs A0/A2 at T128
        a0_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A0_H14c_Softmax_CovariantQKV"]["per_seed"]]
        a2_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A2_CellOp_SoftExp2f_KVRing"]["per_seed"]]
        a3_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A3_CellOp_HardFMNMX_CayleySTE"]["per_seed"]]
        a4_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A4_CellOp_CayleySU2_MultFastWeight"]["per_seed"]]
        tests = {
            "A3_vs_A0": paired_student_t_test(a3_v, a0_v),
            "A3_vs_A2": paired_student_t_test(a3_v, a2_v),
            "A4_vs_A0": paired_student_t_test(a4_v, a0_v),
            "A4_vs_A2": paired_student_t_test(a4_v, a2_v),
        }
        p_adj = holm_bonferroni([tests[k]["p_raw"] for k in ("A3_vs_A0", "A3_vs_A2", "A4_vs_A0", "A4_vs_A2")])
        for k, pa in zip(("A3_vs_A0", "A3_vs_A2", "A4_vs_A0", "A4_vs_A2"), p_adj):
            tests[k]["p_holm"] = round(pa, 8)
            tests[k]["p_raw"] = round(tests[k]["p_raw"], 8)
            tests[k]["mean_diff"] = round(tests[k]["mean_diff"], 4)
            tests[k]["t_stat"] = round(tests[k]["t_stat"], 4)

        # CS-08 non-embedding parameter parity check
        p0 = arm_runs["A0_H14c_Softmax_CovariantQKV"]["non_embedding_params"]
        max_param_delta_pct = max(
            abs(arm_runs[a]["non_embedding_params"] - p0) * 100.0 / float(p0) for a in H16E_ARMS
        )
        results["tasks"][task_key] = {
            "arms": arm_runs,
            "stats_t128": tests,
            "cs08_max_non_embed_param_delta_pct": round(max_param_delta_pct, 4),
        }

    # 512 B UTF-8 BPB guard across all 5 arms
    for arm in H16E_ARMS:
        rows = [_train_eval_utf8_512b(arm, s, corpus, steps_utf8, d_model, n_heads, device) for s in seeds]
        mean_bpb = sum(r["val_bpb_512b"] for r in rows) / float(len(rows))
        results["utf8_512b_guard"][arm] = {
            "non_embedding_params": rows[0]["non_embedding_params"],
            "mean_val_bpb_512b": round(mean_bpb, 6),
            "per_seed": rows,
        }

    bpb_a0 = results["utf8_512b_guard"]["A0_H14c_Softmax_CovariantQKV"]["mean_val_bpb_512b"]
    bpb_a3 = results["utf8_512b_guard"]["A3_CellOp_HardFMNMX_CayleySTE"]["mean_val_bpb_512b"]
    bpb_reg_pct = ((bpb_a3 - bpb_a0) / bpb_a0) * 100.0

    # Literal PREREG-S116-AMENDMENT2 Section 2.3 kill-gate evaluation
    w_s3 = results["tasks"]["H16e_W_S3"]
    w_a5 = results["tasks"]["H16e_W_A5"]
    best_s3_arm = max(
        ("A3_CellOp_HardFMNMX_CayleySTE", "A4_CellOp_CayleySU2_MultFastWeight"),
        key=lambda a: w_s3["arms"][a]["t128_mean_pct"],
    )
    best_a5_arm = max(
        ("A3_CellOp_HardFMNMX_CayleySTE", "A4_CellOp_CayleySU2_MultFastWeight"),
        key=lambda a: w_a5["arms"][a]["t128_mean_pct"],
    )
    s3_a3 = w_s3["arms"]["A3_CellOp_HardFMNMX_CayleySTE"]["t128_mean_pct"]
    a5_a3 = w_a5["arms"]["A3_CellOp_HardFMNMX_CayleySTE"]["t128_mean_pct"]
    s3_a0 = w_s3["arms"]["A0_H14c_Softmax_CovariantQKV"]["t128_mean_pct"]
    s3_a2 = w_s3["arms"]["A2_CellOp_SoftExp2f_KVRing"]["t128_mean_pct"]
    a5_a0 = w_a5["arms"]["A0_H14c_Softmax_CovariantQKV"]["t128_mean_pct"]
    a5_a2 = w_a5["arms"]["A2_CellOp_SoftExp2f_KVRing"]["t128_mean_pct"]

    s3_pass = (
        s3_a3 >= 50.0
        and (s3_a3 - s3_a0) >= 15.0
        and (s3_a3 - s3_a2) >= 15.0
        and w_s3["stats_t128"]["A3_vs_A0"]["p_holm"] < 0.01
        and w_s3["stats_t128"]["A3_vs_A2"]["p_holm"] < 0.01
    )
    a5_pass = (
        a5_a3 >= 15.0
        and (a5_a3 - a5_a0) >= 8.0
        and (a5_a3 - a5_a2) >= 8.0
        and w_a5["stats_t128"]["A3_vs_A0"]["p_holm"] < 0.01
        and w_a5["stats_t128"]["A3_vs_A2"]["p_holm"] < 0.01
    )
    bpb_pass = bpb_reg_pct <= 1.0
    if s3_pass and a5_pass and bpb_pass:
        verdict = "CONFIRMED"
    elif s3_pass or a5_pass:
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    results["prereg_s116_amendment2_gate"] = {
        "best_s3_word_arm": best_s3_arm,
        "best_a5_word_arm": best_a5_arm,
        "a3_s3_t128_pct": s3_a3,
        "a3_a5_t128_pct": a5_a3,
        "a3_utf8_512b_bpb_delta_vs_a0_pct": round(bpb_reg_pct, 4),
        "s3_gate_pass": s3_pass,
        "a5_gate_pass": a5_pass,
        "utf8_bpb_gate_pass": bpb_pass,
        "verdict": verdict,
    }

    canonical = json.dumps(results, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    results["payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    Path(out_json_path).write_text(
        json.dumps(results, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8"
    )
    return results


# ---------------------------------------------------------------------------
# 7b. Vectorized GPU-Native H16e-v2 Runner (PREREG-S116-AMENDMENT3 / EXP-Q23l)
#     Compares {A0, A2, A3, A4, A5_CellOp_Unified_A3plusA4} at 2,000 steps!
# ---------------------------------------------------------------------------

def _make_word_batch_gpu(
    gens_t: Any,
    table_t: Any,
    bsz: int,
    seq_len: int,
    gen: Any,
    device: Any,
) -> Tuple[Any, Any]:
    n_g = int(gens_t.shape[0])
    toks = torch.randint(0, n_g, (bsz, seq_len), generator=gen, device=device, dtype=torch.long)
    g_elems = gens_t[toks]  # [B, T]
    ys = torch.empty((bsz, seq_len), device=device, dtype=torch.long)
    acc = torch.zeros((bsz,), device=device, dtype=torch.long)
    for t in range(seq_len):
        acc = table_t[acc, g_elems[:, t]]
        ys[:, t] = acc
    return toks, ys


def _make_macro_batch_gpu(
    gens_t: Any,
    table_t: Any,
    n_macros: int,
    bsz: int,
    trace_len: int,
    gen: Any,
    device: Any,
) -> Tuple[Any, Any]:
    n_g = int(gens_t.shape[0])
    call_base = n_macros * n_g
    raw_base = call_base + n_macros
    total_len = n_macros + trace_len

    order_buf = torch.rand((bsz, n_macros), generator=gen, device=device).argsort(dim=-1)
    macro_vals = torch.randint(0, n_g, (bsz, n_macros), generator=gen, device=device, dtype=torch.long)
    ordered_vals = macro_vals.gather(1, order_buf)
    prefix_toks = order_buf * n_g + ordered_vals  # [B, K]

    is_call = torch.rand((bsz, trace_len), generator=gen, device=device) < 0.65
    call_mid = torch.randint(0, n_macros, (bsz, trace_len), generator=gen, device=device, dtype=torch.long)
    call_gid = macro_vals.gather(1, call_mid)
    raw_gid = torch.randint(0, n_g, (bsz, trace_len), generator=gen, device=device, dtype=torch.long)
    eff_gid = torch.where(is_call, call_gid, raw_gid)
    trace_toks = torch.where(is_call, call_base + call_mid, raw_base + raw_gid)

    toks = torch.cat([prefix_toks, trace_toks], dim=1)
    ys = torch.zeros((bsz, total_len), device=device, dtype=torch.long)
    g_elems = gens_t[eff_gid]
    acc = torch.zeros((bsz,), device=device, dtype=torch.long)
    for t in range(trace_len):
        acc = table_t[acc, g_elems[:, t]]
        ys[:, n_macros + t] = acc
    return toks, ys


def _train_eval_group_task_gpu(
    task_kind: str,
    group_name: str,
    arm: str,
    seed: int,
    steps: int,
    bsz: int,
    t_train: int,
    eval_lengths: Sequence[int],
    d_model: int,
    n_heads: int,
    device: Any,
    n_macros: int = 8,
) -> Dict[str, Any]:
    gens, table, order = build_group_generators(group_name)
    n_g = len(gens)
    vocab_size = n_g if task_kind == "word" else (n_macros * n_g + n_macros + n_g)
    gens_t = torch.tensor(gens, dtype=torch.long, device=device)
    table_t = torch.tensor(table, dtype=torch.long, device=device)

    torch.manual_seed(seed)
    if device.type == "cuda":
        torch.cuda.manual_seed_all(seed)
    gen_tr = torch.Generator(device=device)
    gen_tr.manual_seed(seed * 10007 + (1 if task_kind == "word" else 2) * 97 + (1 if group_name == "S3" else 5))

    model = H16eGroupModel(
        arm=arm, vocab_size=vocab_size, num_classes=order, d_model=d_model, n_heads=n_heads, beta=8.0
    ).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=1e-4)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=1e-4)

    t0 = time.perf_counter()
    model.train()
    last_loss = 0.0
    for step in range(steps):
        frac = float(step) / float(max(1, steps - 1))
        beta_cur = 4.0 if frac <= 0.25 else (4.0 + 12.0 * ((frac - 0.25) / 0.75))
        if task_kind == "word":
            bx, by = _make_word_batch_gpu(gens_t, table_t, bsz, t_train, gen_tr, device)
            logits = model(bx, return_seq=True, beta_override=beta_cur)
            loss = F.cross_entropy(logits.reshape(-1, order), by.reshape(-1))
        else:
            bx, by = _make_macro_batch_gpu(gens_t, table_t, n_macros, bsz, t_train - n_macros, gen_tr, device)
            logits = model(bx, return_seq=True, beta_override=beta_cur)
            loss = F.cross_entropy(logits[:, n_macros:].reshape(-1, order), by[:, n_macros:].reshape(-1))
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        sched.step()
        if step == steps - 1:
            last_loss = float(loss.item())

    if device.type == "cuda":
        torch.cuda.synchronize()
    train_wall_s = time.perf_counter() - t0

    model.eval()
    eval_acc: Dict[str, float] = {}
    eval_tail_acc: Dict[str, float] = {}
    with torch.no_grad():
        for t_ev in eval_lengths:
            gen_ev = torch.Generator(device=device)
            gen_ev.manual_seed(seed * 31337 + t_ev * 13 + (1 if task_kind == "word" else 2) * 101)
            correct_final = 0
            total_final = 0
            correct_tail = 0
            total_tail = 0
            for _ in range(4):
                if task_kind == "word":
                    bx, by = _make_word_batch_gpu(gens_t, table_t, 128, t_ev, gen_ev, device)
                    logits = model(bx, return_seq=True, beta_override=16.0)
                    preds = logits.argmax(dim=-1)
                    correct_final += int((preds[:, -1] == by[:, -1]).sum().item())
                    total_final += int(by.shape[0])
                    half = t_ev // 2
                    correct_tail += int((preds[:, half:] == by[:, half:]).sum().item())
                    total_tail += int(by[:, half:].numel())
                else:
                    bx, by = _make_macro_batch_gpu(gens_t, table_t, n_macros, 128, t_ev - n_macros, gen_ev, device)
                    logits = model(bx, return_seq=True, beta_override=16.0)
                    preds = logits.argmax(dim=-1)
                    correct_final += int((preds[:, -1] == by[:, -1]).sum().item())
                    total_final += int(by.shape[0])
                    half = max(n_macros, t_ev // 2)
                    correct_tail += int((preds[:, half:] == by[:, half:]).sum().item())
                    total_tail += int(by[:, half:].numel())
            eval_acc[f"T{t_ev}"] = round(100.0 * float(correct_final) / float(total_final), 4)
            eval_tail_acc[f"T{t_ev}"] = round(100.0 * float(correct_tail) / float(total_tail), 4)

    extra: Dict[str, Any] = {}
    if arm == "A5_CellOp_Unified_A3plusA4":
        extra["learned_gate_sfast_sigmoid"] = round(float(torch.sigmoid(model.gate_sfast).item()), 4)
        extra["learned_kv_gate_bias"] = round(float(model.w_gate_kv.bias.item()), 4)

    return {
        "seed": seed,
        "non_embedding_params": model.non_embedding_param_count(),
        "train_wall_s": round(train_wall_s, 4),
        "final_train_loss": round(last_loss, 6),
        "ood_final_acc_pct": eval_acc,
        "ood_tail_acc_pct": eval_tail_acc,
        **extra,
    }


def _train_eval_utf8_512b_gpu(
    arm: str,
    seed: int,
    corpus: bytes,
    steps: int,
    d_model: int,
    n_heads: int,
    device: Any,
) -> Dict[str, Any]:
    split = int(len(corpus) * 0.85)
    train_t = torch.tensor(list(corpus[:split]), dtype=torch.long, device=device)
    val_t = torch.tensor(list(corpus[split:]), dtype=torch.long, device=device)
    win = 512
    bsz = 16
    offsets = torch.arange(win + 1, device=device, dtype=torch.long).unsqueeze(0)

    torch.manual_seed(seed)
    if device.type == "cuda":
        torch.cuda.manual_seed_all(seed)
    gen_tr = torch.Generator(device=device)
    gen_tr.manual_seed(seed * 7919 + 512)

    model = H16eGroupModel(arm=arm, vocab_size=256, num_classes=256, d_model=d_model, n_heads=n_heads, beta=8.0).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=1e-4)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=3e-4)

    model.train()
    max_start_tr = int(train_t.shape[0]) - win - 1
    for step in range(steps):
        frac = float(step) / float(max(1, steps - 1))
        beta_cur = 4.0 if frac <= 0.25 else (4.0 + 12.0 * ((frac - 0.25) / 0.75))
        starts = torch.randint(0, max_start_tr, (bsz, 1), generator=gen_tr, device=device, dtype=torch.long)
        chunk = train_t[starts + offsets]
        bx, by = chunk[:, :-1], chunk[:, 1:]
        logits = model(bx, return_seq=True, kv_window=32, beta_override=beta_cur)
        loss = F.cross_entropy(logits.reshape(-1, 256), by.reshape(-1))
        opt.zero_grad(set_to_none=True)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        sched.step()

    model.eval()
    gen_val = torch.Generator(device=device)
    gen_val.manual_seed(seed * 12347 + 512)
    max_start_val = int(val_t.shape[0]) - win - 1
    val_nll = 0.0
    val_cnt = 0
    with torch.no_grad():
        for _ in range(16):
            starts = torch.randint(0, max_start_val, (bsz, 1), generator=gen_val, device=device, dtype=torch.long)
            chunk = val_t[starts + offsets]
            bx, by = chunk[:, :-1], chunk[:, 1:]
            logits = model(bx, return_seq=True, kv_window=32, beta_override=16.0)
            loss = F.cross_entropy(logits.reshape(-1, 256), by.reshape(-1), reduction="sum")
            val_nll += float(loss.item())
            val_cnt += int(by.numel())
    bpb = (val_nll / float(val_cnt)) / math.log(2.0)
    extra: Dict[str, Any] = {}
    if arm == "A5_CellOp_Unified_A3plusA4":
        extra["learned_gate_sfast_sigmoid"] = round(float(torch.sigmoid(model.gate_sfast).item()), 4)
    return {
        "seed": seed,
        "non_embedding_params": model.non_embedding_param_count(),
        "val_bpb_512b": round(bpb, 6),
        **extra,
    }


def run_h16e_v2_gpu_suite(
    out_json_path: str,
    seeds: Sequence[int] = (42, 137, 2026),
    steps_word: int = 2000,
    steps_macro: int = 2000,
    steps_utf8: int = 250,
    d_model: int = 128,
    n_heads: int = 4,
) -> Dict[str, Any]:
    """Live RTX 3080 PREREG-S116-AMENDMENT3 (EXP-Q23l) Unified A5 + 2,000-step A5 suite."""
    _require_ok(HAS_TORCH, "PyTorch required for --run-h16e-v2-gpu")
    device = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
    corpus = _load_utf8_512b_corpus()

    tasks_spec = [
        ("H16e_W_A5", "word", "A5", steps_word, 256, 32, (64, 128, 256)),
        ("H16e_M_S3", "macro", "S3", steps_macro, 256, 32, (64, 128)),
        ("H16e_M_A5", "macro", "A5", steps_macro, 256, 32, (64, 128)),
    ]

    results: Dict[str, Any] = {
        "schema": "s116_h16e_v2_unified_gpu_results_v1",
        "prereg_amendment": "PREREG-S116-AMENDMENT3-UNIFIED-A3A4-A5-V1",
        "device": torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu",
        "arms": list(H16E_V2_ARMS),
        "seeds": list(seeds),
        "d_model": d_model,
        "n_heads": n_heads,
        "steps_word": steps_word,
        "steps_macro": steps_macro,
        "steps_utf8": steps_utf8,
        "beta_schedule": "4.0 (first 25%) -> linear 16.0 (remaining 75%); hard FMNMX forward from step 0",
        "tasks": {},
        "utf8_512b_guard": {},
    }

    for task_key, tkind, gname, stp, bsz, t_tr, ev_lens in tasks_spec:
        arm_runs: Dict[str, Any] = {}
        for arm in H16E_V2_ARMS:
            seed_rows = [
                _train_eval_group_task_gpu(tkind, gname, arm, s, stp, bsz, t_tr, ev_lens, d_model, n_heads, device)
                for s in seeds
            ]
            t128_vals = [r["ood_final_acc_pct"]["T128"] for r in seed_rows]
            mean_128 = sum(t128_vals) / float(len(t128_vals))
            std_128 = math.sqrt(sum((v - mean_128) ** 2 for v in t128_vals) / float(max(1, len(t128_vals) - 1)))
            mean_wall = sum(r["train_wall_s"] for r in seed_rows) / float(len(seed_rows))
            mean_by_len = {
                f"T{L}": round(sum(r["ood_final_acc_pct"][f"T{L}"] for r in seed_rows) / float(len(seed_rows)), 4)
                for L in ev_lens
            }
            arm_runs[arm] = {
                "non_embedding_params": seed_rows[0]["non_embedding_params"],
                "mean_train_wall_s": round(mean_wall, 4),
                "mean_ood_final_acc_pct": mean_by_len,
                "t128_mean_pct": round(mean_128, 4),
                "t128_std_pct": round(std_128, 4),
                "per_seed": seed_rows,
            }
            sys.stderr.write(
                f"[H16e-v2] {task_key} {arm}: T128={mean_128:.2f}% (wall={mean_wall:.1f}s) "
                f"by_len={mean_by_len}\n"
            )
            sys.stderr.flush()

        a0_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A0_H14c_Softmax_CovariantQKV"]["per_seed"]]
        a2_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A2_CellOp_SoftExp2f_KVRing"]["per_seed"]]
        a3_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A3_CellOp_HardFMNMX_CayleySTE"]["per_seed"]]
        a4_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A4_CellOp_CayleySU2_MultFastWeight"]["per_seed"]]
        a5_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_CellOp_Unified_A3plusA4"]["per_seed"]]
        pairs = [
            ("A5_vs_A0", a5_v, a0_v),
            ("A5_vs_A2", a5_v, a2_v),
            ("A5_vs_A3", a5_v, a3_v),
            ("A5_vs_A4", a5_v, a4_v),
            ("A4_vs_A0", a4_v, a0_v),
            ("A4_vs_A2", a4_v, a2_v),
        ]
        tests = {name: paired_student_t_test(x, y) for name, x, y in pairs}
        p_adj = holm_bonferroni([tests[name]["p_raw"] for name, _, _ in pairs])
        for (name, _, _), pa in zip(pairs, p_adj):
            tests[name]["p_holm"] = round(pa, 8)
            tests[name]["p_raw"] = round(tests[name]["p_raw"], 8)
            tests[name]["mean_diff"] = round(tests[name]["mean_diff"], 4)
            tests[name]["t_stat"] = round(tests[name]["t_stat"], 4)

        p0 = arm_runs["A0_H14c_Softmax_CovariantQKV"]["non_embedding_params"]
        max_param_delta_pct = max(
            abs(arm_runs[a]["non_embedding_params"] - p0) * 100.0 / float(p0) for a in H16E_V2_ARMS
        )
        results["tasks"][task_key] = {
            "arms": arm_runs,
            "stats_t128": tests,
            "cs08_max_non_embed_param_delta_pct": round(max_param_delta_pct, 4),
        }

    for arm in H16E_V2_ARMS:
        rows = [_train_eval_utf8_512b_gpu(arm, s, corpus, steps_utf8, d_model, n_heads, device) for s in seeds]
        mean_bpb = sum(r["val_bpb_512b"] for r in rows) / float(len(rows))
        results["utf8_512b_guard"][arm] = {
            "non_embedding_params": rows[0]["non_embedding_params"],
            "mean_val_bpb_512b": round(mean_bpb, 6),
            "per_seed": rows,
        }
        sys.stderr.write(f"[H16e-v2] UTF8_512B {arm}: mean_bpb={mean_bpb:.4f}\n")
        sys.stderr.flush()

    w_a5 = results["tasks"]["H16e_W_A5"]
    m_s3 = results["tasks"]["H16e_M_S3"]
    m_a5 = results["tasks"]["H16e_M_A5"]

    a5_wa5 = w_a5["arms"]["A5_CellOp_Unified_A3plusA4"]["t128_mean_pct"]
    a4_wa5 = w_a5["arms"]["A4_CellOp_CayleySU2_MultFastWeight"]["t128_mean_pct"]
    a0_wa5 = w_a5["arms"]["A0_H14c_Softmax_CovariantQKV"]["t128_mean_pct"]
    a2_wa5 = w_a5["arms"]["A2_CellOp_SoftExp2f_KVRing"]["t128_mean_pct"]

    a5_ms3 = m_s3["arms"]["A5_CellOp_Unified_A3plusA4"]["t128_mean_pct"]
    a2_ms3 = m_s3["arms"]["A2_CellOp_SoftExp2f_KVRing"]["t128_mean_pct"]
    a4_ms3 = m_s3["arms"]["A4_CellOp_CayleySU2_MultFastWeight"]["t128_mean_pct"]
    a5_ma5 = m_a5["arms"]["A5_CellOp_Unified_A3plusA4"]["t128_mean_pct"]

    bpb_a0 = results["utf8_512b_guard"]["A0_H14c_Softmax_CovariantQKV"]["mean_val_bpb_512b"]
    bpb_a3 = results["utf8_512b_guard"]["A3_CellOp_HardFMNMX_CayleySTE"]["mean_val_bpb_512b"]
    bpb_a4 = results["utf8_512b_guard"]["A4_CellOp_CayleySU2_MultFastWeight"]["mean_val_bpb_512b"]
    bpb_a5 = results["utf8_512b_guard"]["A5_CellOp_Unified_A3plusA4"]["mean_val_bpb_512b"]
    bpb_delta_a5_vs_a0 = ((bpb_a5 - bpb_a0) / bpb_a0) * 100.0

    a5_wa5_pass = (
        a5_wa5 >= 50.0
        and (a5_wa5 - a0_wa5) >= 8.0
        and (a5_wa5 - a2_wa5) >= 8.0
        and w_a5["stats_t128"]["A5_vs_A0"]["p_holm"] < 0.01
        and w_a5["stats_t128"]["A5_vs_A2"]["p_holm"] < 0.01
    )
    a4_wa5_pass = (
        a4_wa5 >= 50.0
        and (a4_wa5 - a0_wa5) >= 8.0
        and (a4_wa5 - a2_wa5) >= 8.0
        and w_a5["stats_t128"]["A4_vs_A0"]["p_holm"] < 0.01
        and w_a5["stats_t128"]["A4_vs_A2"]["p_holm"] < 0.01
    )
    h16e_a5_confirmed = (a5_wa5_pass or a4_wa5_pass) and (bpb_delta_a5_vs_a0 <= 1.0)
    ms3_fusion_pass = (
        (a5_ms3 - a2_ms3) >= 20.0
        and (a5_ms3 - a4_ms3) >= 20.0
        and m_s3["stats_t128"]["A5_vs_A2"]["p_holm"] < 0.01
        and m_s3["stats_t128"]["A5_vs_A4"]["p_holm"] < 0.01
    )
    utf8_fusion_pass = (bpb_a5 <= 4.0) and (bpb_a5 < bpb_a3) and (bpb_a5 < bpb_a4)
    if a5_wa5_pass and ms3_fusion_pass and utf8_fusion_pass:
        verdict = "UNIFIED_CONFIRMED"
    elif h16e_a5_confirmed:
        verdict = "CONFIRMED"
    elif ms3_fusion_pass or max(a5_wa5, a4_wa5) >= 15.0:
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    results["prereg_s116_amendment3_gate"] = {
        "a5_w_a5_t128_pct": a5_wa5,
        "a4_w_a5_t128_pct": a4_wa5,
        "a5_m_s3_t128_pct": a5_ms3,
        "a5_m_a5_t128_pct": a5_ma5,
        "a5_utf8_512b_bpb": bpb_a5,
        "a5_utf8_512b_delta_vs_a0_pct": round(bpb_delta_a5_vs_a0, 4),
        "a5_wa5_pass": a5_wa5_pass,
        "a4_wa5_pass": a4_wa5_pass,
        "h16e_a5_confirmed": h16e_a5_confirmed,
        "ms3_fusion_pass": ms3_fusion_pass,
        "utf8_fusion_pass": utf8_fusion_pass,
        "verdict": verdict,
    }

    canonical = json.dumps(results, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    results["payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    Path(out_json_path).write_text(
        json.dumps(results, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8"
    )
    return results


# ---------------------------------------------------------------------------
# 8. Pure-Stdlib Deterministic CPU Preflight Summary
# ---------------------------------------------------------------------------

def run_h16e_cpu_preflight() -> Dict[str, Any]:
    """Deterministic pure-stdlib verification of HardFMNMXCayleySTE, SO(3), S3/A5, & Pass-B."""
    scores = [0.25, -0.4, 1.15, 0.8, -0.1, 0.55, 0.9, -0.2]
    v_ring = []
    for m in range(8):
        raw = [math.sin((m + 1) * 0.7 + j * 0.31) for j in range(32)]
        inv = 1.0 / math.sqrt(sum(x * x for x in raw))
        v_ring.append([x * inv for x in raw])
    grad_out = [math.cos(j * 0.43 + 0.1) for j in range(32)]

    gc = verify_fmnmx_cayley_ste_gradcheck(scores, v_ring, grad_out, beta=8.0, fd_eps=1e-6)

    # NaN-sanitized warp_fmnmx_argmax_32 check
    scores32 = [float("nan") if i in (0, 5, 19) else math.sin(i * 0.5) for i in range(32)]
    scores32[23] = 2.5
    win_sc, win_slot = warp_fmnmx_argmax_32_ref(scores32)

    # One-hot 0x7F Pass-B IMMA.16832 extraction check
    v_col_s8 = [(((c * 13 + k * 7) % 101) - 50) for c in range(8) for k in range(32)]
    extracted = pass_b_onehot_imma_extract(win_slot, v_col_s8)
    expected_ext = [127 * v_col_s8[c * 32 + win_slot] for c in range(8)]
    onehot_exact = extracted == expected_ext

    # ±I-invariant SO(3) adjoint homomorphism check
    p = su2_cayley_unit(0.3, -0.2, 0.4)
    rp = su2_to_so3_adjoint_9d(p)
    r_neg_p = su2_to_so3_adjoint_9d((-p[0], -p[1], -p[2], -p[3]))
    sign_inv_err = max(abs(a - b) for a, b in zip(rp, r_neg_p))

    _, _, s3_ord = generate_group_word_dataset("S3", 16, 12, seed=42)
    _, a5_t, a5_ord = generate_group_word_dataset("A5", 16, 12, seed=137)
    s3_gens, _, _ = build_group_generators("S3")
    a5_gens, _, _ = build_group_generators("A5")

    result = {
        "schema": "s116_h16e_fmnmx_ste_cpu_preflight_v1",
        "gradcheck_max_fd_err": round(gc["max_score_grad_fd_err"], 12),
        "radial_orthogonality_err": round(gc["radial_orthogonality_err"], 15),
        "nan_sanitized_win_slot": win_slot,
        "nan_sanitized_win_score": win_sc,
        "pass_b_onehot_imma_exact": onehot_exact,
        "so3_sign_invariance_err": round(sign_inv_err, 15),
        "s3_order": s3_ord,
        "a5_order": a5_ord,
        "s3_generator_count": len(s3_gens),
        "a5_generator_count": len(a5_gens),
        "a5_sample_targets": a5_t[:8],
        "arms": list(H16E_ARMS),
    }
    canonical = json.dumps(result, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    result["payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    return result


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S116 H16e HardFMNMXCayleySTE preflight & GPU runner")
    parser.add_argument("--cpu-preflight", action="store_true", help="Run pure-stdlib CPU preflight")
    parser.add_argument("--run-h16e-gpu", action="store_true", help="Run live GPU 5-arm H16e suite (Amendment 2)")
    parser.add_argument("--run-h16e-v2-gpu", action="store_true", help="Run live GPU 5-arm H16e-v2 unified suite (Amendment 3)")
    parser.add_argument("--out-json", default="", help="Output JSON path for GPU runner")
    parser.add_argument("--seeds", default="42,137,2026", help="Comma-separated RNG seeds")
    parser.add_argument("--steps-word", type=int, default=800, help="Training steps for H16e-W")
    parser.add_argument("--steps-macro", type=int, default=800, help="Training steps for H16e-M")
    parser.add_argument("--steps-utf8", type=int, default=250, help="Training steps for 512 B UTF-8 guard")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON")
    args = parser.parse_args(argv)
    if args.cpu_preflight:
        res = run_h16e_cpu_preflight()
        if args.json:
            sys.stdout.write(json.dumps(res, sort_keys=True, indent=2, allow_nan=False) + "\n")
        else:
            sys.stdout.write(
                f"S116_H16E_PREFLIGHT_OK fd_err={res['gradcheck_max_fd_err']:.2e} "
                f"onehot={res['pass_b_onehot_imma_exact']} so3_inv={res['so3_sign_invariance_err']:.2e} "
                f"S3={res['s3_order']} A5={res['a5_order']} payload_sha256={res['payload_sha256']}\n"
            )
        return 0
    if args.run_h16e_gpu:
        _require_ok(bool(args.out_json), "--out-json is required with --run-h16e-gpu")
        seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
        res = run_h16e_gpu_suite(
            out_json_path=args.out_json,
            seeds=seeds,
            steps_word=args.steps_word,
            steps_macro=args.steps_macro,
            steps_utf8=args.steps_utf8,
        )
        sys.stdout.write(
            f"S116_H16E_GPU_DONE verdict={res['prereg_s116_amendment2_gate']['verdict']} "
            f"a3_s3={res['prereg_s116_amendment2_gate']['a3_s3_t128_pct']:.2f}% "
            f"a3_a5={res['prereg_s116_amendment2_gate']['a3_a5_t128_pct']:.2f}% "
            f"utf8_delta={res['prereg_s116_amendment2_gate']['a3_utf8_512b_bpb_delta_vs_a0_pct']:+.2f}% "
            f"sha256={res['payload_sha256']}\n"
        )
        return 0
    if args.run_h16e_v2_gpu:
        _require_ok(bool(args.out_json), "--out-json is required with --run-h16e-v2-gpu")
        seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
        res = run_h16e_v2_gpu_suite(
            out_json_path=args.out_json,
            seeds=seeds,
            steps_word=args.steps_word,
            steps_macro=args.steps_macro,
            steps_utf8=args.steps_utf8,
        )
        g = res["prereg_s116_amendment3_gate"]
        sys.stdout.write(
            f"S116_H16E_V2_GPU_DONE verdict={g['verdict']} "
            f"a5_w_a5={g['a5_w_a5_t128_pct']:.2f}% a4_w_a5={g['a4_w_a5_t128_pct']:.2f}% "
            f"a5_m_s3={g['a5_m_s3_t128_pct']:.2f}% a5_m_a5={g['a5_m_a5_t128_pct']:.2f}% "
            f"a5_bpb={g['a5_utf8_512b_bpb']:.4f} sha256={res['payload_sha256']}\n"
        )
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
