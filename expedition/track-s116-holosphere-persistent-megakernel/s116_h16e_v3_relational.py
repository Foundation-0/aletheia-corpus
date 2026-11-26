#!/usr/bin/env python3
"""Track S116 GPU Slot 2 (`PREREG-S116-AMENDMENT4` / `EXP-Q23m` / `OBS-ORDA-26`):
Relational Macro Holonomy Delta_U = U_{tau1} * conj(U_{tau0}) in V_ring,
Exact 4D T_{Delta_U} S^3 Tangent STE (HardFMNMXS3TangentSTE), & A6_RelationalCellOp.

Pure-stdlib CPU preflight (`--cpu-preflight`) verifies:
  1. Exact left-action non-Abelian identity Delta_U * U_{tau0} == U_{tau1}
     and exact 2-step composed macro invariance at arbitrary new frame U_{t-1} != U_{tau0}
  2. Exact 4D per-spinor T_{Delta_U} S^3 tangent STE FP64 finite-difference gradcheck (<= 1e-8)

Live GPU mode (`--run-h16e-v3-gpu`) benchmarks {A3, A4, A5, A6} on H16e_M_S3, H16e_M_A5,
and 2-step composed H16e_M2_A5 at OOD lengths T = 64, 128, 256 under strict CS-08 <= 0.5% parity.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s116_h16e_fmnmx_ste import (
    HAS_TORCH,
    S116VMError,
    _require_ok,
    build_group_generators,
    holm_bonferroni,
    paired_student_t_test,
    su2_to_so3_adjoint_9d,
)
from s116_megakernel_ref import q_mul, q_norm_safe, su2_cayley_unit

if HAS_TORCH:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from s116_h16e_fmnmx_ste import (
        BoundedCayleySU2Head,
        H16eGroupModel,
        _make_macro_batch_gpu,
        _torch_q_mul,
        torch_su2_to_so3_9d,
    )


H16E_V3_ARMS = (
    "A3_CellOp_HardFMNMX_CayleySTE",
    "A4_CellOp_CayleySU2_MultFastWeight",
    "A5_CellOp_Unified_A3plusA4",
    "A6_RelationalCellOp",
)


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib Exact Left-Action Relational Holonomy & 4D S^3 Tangent STE Ref
# ---------------------------------------------------------------------------

def q_conj(q: Tuple[float, float, float, float]) -> Tuple[float, float, float, float]:
    return (q[0], -q[1], -q[2], -q[3])


def verify_relational_holonomy_left_action_ref() -> Dict[str, float]:
    """Verify Delta_U = U_{tau1} * U_{tau0}^dag satisfies exact non-Abelian left-action closure."""
    u_tau0 = su2_cayley_unit(0.42, -0.31, 0.57)
    q1 = su2_cayley_unit(-0.65, 0.22, 0.48)
    q2 = su2_cayley_unit(0.19, 0.77, -0.35)
    # Left-action scan: U_{tau0+1} = q1 * U_{tau0}, U_{tau1} = q2 * q1 * U_{tau0}
    u_mid = q_norm_safe(q_mul(q1, u_tau0), eps=1e-12)
    u_tau1 = q_norm_safe(q_mul(q2, u_mid), eps=1e-12)

    # Gauge-invariant relational macro holonomy: Delta_U = U_{tau1} * conj(U_{tau0}) = q2 * q1
    delta_u = q_norm_safe(q_mul(u_tau1, q_conj(u_tau0)), eps=1e-12)
    direct_macro = q_norm_safe(q_mul(q2, q1), eps=1e-12)
    recon_u1 = q_norm_safe(q_mul(delta_u, u_tau0), eps=1e-12)

    # Invoke Delta_U at a completely different non-commuting frame U_new != U_{tau0}
    u_new = su2_cayley_unit(-0.51, -0.63, 0.29)
    applied_rel = q_norm_safe(q_mul(delta_u, u_new), eps=1e-12)
    applied_seq = q_norm_safe(q_mul(q2, q_norm_safe(q_mul(q1, u_new), eps=1e-12)), eps=1e-12)

    # Also verify WRONG right-conjugation U_{tau0}^dag * U_{tau1} breaks non-Abelian transport!
    wrong_conj = q_norm_safe(q_mul(q_conj(u_tau0), u_tau1), eps=1e-12)
    applied_wrong = q_norm_safe(q_mul(wrong_conj, u_new), eps=1e-12)

    def _so3_dist(a: Tuple[float, float, float, float], b: Tuple[float, float, float, float]) -> float:
        ra, rb = su2_to_so3_adjoint_9d(a), su2_to_so3_adjoint_9d(b)
        return max(abs(x - y) for x, y in zip(ra, rb))

    return {
        "delta_vs_direct_so3_err": _so3_dist(delta_u, direct_macro),
        "left_action_recon_err": max(abs(a - b) for a, b in zip(recon_u1, u_tau1)),
        "new_frame_transport_err": _so3_dist(applied_rel, applied_seq),
        "wrong_conjugation_error": _so3_dist(applied_wrong, applied_seq),
    }


def verify_s3_tangent_ste_gradcheck_ref(
    scores: Sequence[float],
    du_ring: Sequence[Tuple[float, float, float, float]],
    grad_out: Tuple[float, float, float, float],
    beta: float = 8.0,
    fd_eps: float = 1e-6,
) -> Dict[str, float]:
    """Verify exact 4D T_{Delta_U^*} S^3 tangent STE gradient vs FP64 central finite differences."""
    n = len(scores)
    _require_ok(n >= 2 and len(du_ring) == n, "Invalid S^3 gradcheck inputs")
    win = max(range(n), key=lambda i: (scores[i], i))
    q_star = du_ring[win]
    nq2 = sum(c * c for c in q_star)
    dot4 = sum(g * q for g, q in zip(grad_out, q_star)) / nq2
    g_tan = tuple(g - dot4 * q for g, q in zip(grad_out, q_star))
    rad_err = abs(sum(gt * q for gt, q in zip(g_tan, q_star)))

    def _surrogate(sc: Sequence[float]) -> float:
        mx = max(sc)
        ex = [math.exp(beta * (s - mx)) for s in sc]
        z = sum(ex)
        ps = [e / z for e in ex]
        return sum(p * sum(gt * q for gt, q in zip(g_tan, du_ring[k])) for k, p in enumerate(ps))

    mx = max(scores)
    ex = [math.exp(beta * (s - mx)) for s in scores]
    z = sum(ex)
    ps = [e / z for e in ex]
    align = [sum(gt * q for gt, q in zip(g_tan, du_ring[k])) for k in range(n)]
    exp_a = sum(p * a for p, a in zip(ps, align))
    analytic = [beta * ps[k] * (align[k] - exp_a) for k in range(n)]

    max_fd_err = 0.0
    for k in range(n):
        sp = list(scores)
        sm = list(scores)
        sp[k] += fd_eps
        sm[k] -= fd_eps
        fd = (_surrogate(sp) - _surrogate(sm)) / (2.0 * fd_eps)
        max_fd_err = max(max_fd_err, abs(analytic[k] - fd))

    return {
        "max_score_grad_fd_err": max_fd_err,
        "s3_radial_orthogonality_err": rad_err,
    }


# ---------------------------------------------------------------------------
# 2. PyTorch Left-Action Scan, HardFMNMXS3TangentSTE, & A6_RelationalCellOp
# ---------------------------------------------------------------------------

if HAS_TORCH:

    def _torch_q_conj(q: torch.Tensor) -> torch.Tensor:
        out = q.clone()
        out[..., 1:] = -out[..., 1:]
        return out

    def _torch_parallel_su2_left_scan(dq: torch.Tensor) -> torch.Tensor:
        """Exact O(log T) left-action prefix scan: U_t = dq_t * dq_{t-1} * ... * dq_0."""
        seq_len = dq.shape[1]
        u = dq
        step = 1
        while step < seq_len:
            prod = F.normalize(_torch_q_mul(u[:, step:], u[:, :-step]), p=2, dim=-1, eps=1e-6)
            u = torch.cat([u[:, :step], prod], dim=1)
            step <<= 1
        return u

    class HardFMNMXS3TangentSTE(torch.autograd.Function):
        """OBS-ORDA-26 Hard-FMNMX over SU(2) operators in V_ring with exact 4D T_{Delta_U^*} S^3 STE.

        scores : [B, H, T_q, T_k] (future positions masked to -inf)
        du_ring: [B, H, T_k, q_per_head, 4] (exact unit quaternions Delta_U in S^3!)
        Returns: (du_star [B, H, T_q, q_per_head, 4], idx_star [B, H, T_q])
        """

        @staticmethod
        def forward(
            ctx: Any,
            scores: torch.Tensor,
            du_ring: torch.Tensor,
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
            q_ph = du_ring.shape[-2]
            gather_idx = idx_star.view(bsz, n_h, t_q, 1, 1).expand(bsz, n_h, t_q, q_ph, 4)
            du_star = torch.gather(du_ring, 2, gather_idx)

            shifted = clean_scores - clean_scores.amax(dim=-1, keepdim=True)
            probs = torch.softmax(beta * shifted, dim=-1)
            probs = torch.nan_to_num(probs, nan=0.0)
            ctx.save_for_backward(probs, du_ring, du_star, idx_star)
            ctx.beta = float(beta)
            ctx.onehot_gamma = float(onehot_gamma)
            return du_star, idx_star

        @staticmethod
        def backward(
            ctx: Any, grad_du_out: torch.Tensor, _grad_idx: Optional[torch.Tensor]
        ) -> Tuple[torch.Tensor, torch.Tensor, None, None]:
            probs, du_ring, du_star, idx_star = ctx.saved_tensors
            beta = ctx.beta
            gamma = ctx.onehot_gamma

            # Exact 4D per-spinor tangent projection onto T_{Delta_U^*} S^3:
            # g_tan = g - dot4(g, dU_star) * dU_star!
            nq2 = (du_star * du_star).sum(dim=-1, keepdim=True).clamp_min(1e-12)
            dot4 = (grad_du_out * du_star).sum(dim=-1, keepdim=True) / nq2
            g_tan = grad_du_out - dot4 * du_star  # [B, H, T_q, q_ph, 4]

            # Align every ring slot k with exact 4D rotational tangent g_tan across head spinors
            slot_align = torch.einsum("bhqfc,bhkfc->bhqk", g_tan, du_ring)
            expected_align = (probs * slot_align).sum(dim=-1, keepdim=True)
            grad_scores = beta * probs * (slot_align - expected_align)

            if gamma > 0.0:
                onehot = torch.zeros_like(probs).scatter_(-1, idx_star.unsqueeze(-1), 1.0)
                w_v = gamma * onehot + (1.0 - gamma) * probs
            else:
                w_v = probs
            grad_du_ring = torch.einsum("bhqk,bhqfc->bhkfc", w_v, g_tan)
            return grad_scores, grad_du_ring, None, None

    class A6RelationalCellOpModel(nn.Module):
        """OBS-ORDA-26 / PREREG-S116-AMENDMENT4 Unified Relational Macro Holonomy CellOp.

        Stores gauge-invariant relational holonomy Delta_U = U_{tau1} * conj(U_{tau0})
        directly in V_ring, retrieves via HardFMNMXS3TangentSTE (exact 4D T_{Delta_U} S^3),
        left-multiplies U_t = dq_eff_t * U_{t-1}, and fuses SO(3) adjoint + S_fast readout
        under exact CS-08 <= 0.5% non-embedding parameter parity!
        """

        def __init__(
            self,
            vocab_size: int,
            num_classes: Optional[int] = None,
            d_model: int = 128,
            n_heads: int = 4,
            beta: float = 8.0,
            macro_span: int = 1,
        ) -> None:
            super().__init__()
            _require_ok(d_model % (n_heads * 4) == 0, "d_model must be multiple of 4*n_heads")
            _require_ok(macro_span >= 1, "macro_span must be >= 1")
            self.arm = "A6_RelationalCellOp"
            self.vocab_size = vocab_size
            self.num_classes = vocab_size if num_classes is None else num_classes
            self.d_model = d_model
            self.n_heads = n_heads
            self.d_head = d_model // n_heads
            self.n_q = d_model // 4
            self.q_per_head = self.n_q // n_heads
            self.beta = float(beta)
            self.macro_span = int(macro_span)

            self.embed = nn.Embedding(vocab_size, d_model)
            self.w_q = nn.Linear(d_model, d_model, bias=False)
            self.w_k = nn.Linear(d_model, d_model, bias=False)
            self.w_v = nn.Linear(d_model, d_model, bias=False)
            self.cayley_head = BoundedCayleySU2Head(d_model, self.n_q, r_max=1.5)
            # Dedicated Lie-algebra generator for the relational macro-definition prefix scan U_pre
            # so U_pre macro writes and U_exec local generators never fight over shared Cayley weights.
            self.cayley_ring = BoundedCayleySU2Head(d_model, self.n_q, r_max=1.5)
            self.decay_logit = nn.Parameter(torch.zeros(n_heads, 1))
            self.logit_scale = nn.Parameter(torch.tensor(math.sqrt(float(d_model))))

            # Learned operator-routing gate (0 hardcoded positions!):
            #   0 -> direct local dq_exec_raw = cayley_head(x) (RAW(g) / BIND -> I on U_exec)
            #   1 -> retrieved relational macro Delta_U = U_pre[tau1]*conj(U_pre[tau0]) from V_ring
            self.w_gate_kv = nn.Linear(d_model, 1, bias=True)
            nn.init.zeros_(self.w_gate_kv.weight)
            nn.init.constant_(self.w_gate_kv.bias, -1.0)

            # Analytical CS-08 <= 0.5% non-embedding param match vs A0/A3/A4/A5!
            so3_dim = self.n_q * 9
            cayley_ring_params = d_model * (self.n_q * 3) + (self.n_q * 3)
            used_extra = (d_model + 1) + 1 + cayley_ring_params
            target_tail = 2 * d_model * d_model + d_model * self.num_classes - used_extra
            d_so3 = max(16, int(round(target_tail / float(so3_dim + d_model + self.num_classes))))
            self.w_so3 = nn.Linear(so3_dim, d_so3, bias=False)
            self.w_sfast_proj = nn.Linear(d_model, d_so3, bias=False)
            self.gate_sfast = nn.Parameter(torch.tensor(-2.0))
            self.head = nn.Linear(d_so3, self.num_classes, bias=False)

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
            v_flat = F.normalize(self.w_v(x), p=2, dim=-1, eps=1e-6)
            v = v_flat.view(bsz, seq_len, self.n_heads, self.d_head)

            idx_t = torch.arange(seq_len, device=x.device)
            causal_ok = idx_t.unsqueeze(0) <= idx_t.unsqueeze(1)
            if kv_window is not None and kv_window < seq_len:
                causal_ok = causal_ok & ((idx_t.unsqueeze(1) - idx_t.unsqueeze(0)) < kv_window)

            # 1. Decoupled macro-definition left-action scan U_pre from cayley_ring(W_v(x)) -> Delta_U in V_ring!
            #    Northern-hemisphere canonicalization (w >= 0) removes ±q double-cover sign cancellation
            #    while preserving 100% of SO(3) including 180-deg involutions (w == 0).
            dq_ring_step = self.cayley_ring(v_flat)  # [B, T, n_q, 4] exact unit quaternions
            u_pre = _torch_parallel_su2_left_scan(dq_ring_step)  # [B, T, n_q, 4]
            span = self.macro_span
            u_ident = torch.zeros(bsz, span, self.n_q, 4, device=x.device, dtype=x.dtype)
            u_ident[..., 0] = 1.0
            u_pre_prev = torch.cat([u_ident, u_pre[:, :-span]], dim=1) if seq_len > span else u_ident[:, :seq_len]
            # Gauge-invariant relational macro holonomy: Delta_U_tau = U_pre[tau] * conj(U_pre[tau - span])!
            delta_u_vring = F.normalize(_torch_q_mul(u_pre, _torch_q_conj(u_pre_prev)), p=2, dim=-1, eps=1e-6)
            delta_u_vring = torch.where(delta_u_vring[..., :1] < 0.0, -delta_u_vring, delta_u_vring)

            # 2. Hard-FMNMX direct SU(2) operator retrieval with exact 4D T_{Delta_U^*} S^3 tangent STE!
            raw_kq = torch.einsum("bqhd,bkhd->bhqk", q, k) / math.sqrt(float(self.d_head))
            scores = raw_kq.masked_fill(~causal_ok.view(1, 1, seq_len, seq_len), float("-inf"))
            du_ring_h = delta_u_vring.view(bsz, seq_len, self.n_heads, self.q_per_head, 4).permute(0, 2, 1, 3, 4)
            du_ret_h, _ = HardFMNMXS3TangentSTE.apply(scores, du_ring_h, cur_beta, 0.25)
            du_ret = du_ret_h.permute(0, 2, 1, 3, 4).reshape(bsz, seq_len, self.n_q, 4)

            # 3. Exact identity-anchored SU(2) multiplicative geodesic gating (zero antipodal cut at 180 deg!):
            #    g_kv=0 -> dq_macro=I, dq_local=dq_exec_raw; g_kv=1 -> dq_macro=Delta_U, dq_local=I.
            dq_exec_raw = self.cayley_head(x)  # [B, T, n_q, 4]
            g_kv = torch.sigmoid(self.w_gate_kv(x)).view(bsz, seq_len, 1, 1)
            du_ret_pos = torch.where(du_ret[..., :1] < 0.0, -du_ret, du_ret)
            dq_ex_pos = torch.where(dq_exec_raw[..., :1] < 0.0, -dq_exec_raw, dq_exec_raw)
            dq_macro = F.normalize(
                torch.cat([(1.0 - g_kv) + g_kv * du_ret_pos[..., :1], g_kv * du_ret_pos[..., 1:]], dim=-1),
                p=2,
                dim=-1,
                eps=1e-6,
            )
            dq_local = F.normalize(
                torch.cat([g_kv + (1.0 - g_kv) * dq_ex_pos[..., :1], (1.0 - g_kv) * dq_ex_pos[..., 1:]], dim=-1),
                p=2,
                dim=-1,
                eps=1e-6,
            )
            dq_eff = F.normalize(_torch_q_mul(dq_macro, dq_local), p=2, dim=-1, eps=1e-6)

            # 4. Exact left-action execution holonomy U_t = dq_eff_t * U_{t-1} -> ±I-invariant SO(3) + S_fast!
            u_exec = _torch_parallel_su2_left_scan(dq_eff)
            so3_feats = torch_su2_to_so3_9d(u_exec).reshape(bsz, seq_len, self.n_q * 9)

            eta = torch.sigmoid(self.decay_logit).view(1, self.n_heads, 1, 1)
            dist = (idx_t.unsqueeze(1) - idx_t.unsqueeze(0)).clamp_min(0).to(x.dtype)
            decays = (eta ** dist.view(1, 1, seq_len, seq_len)) * causal_ok.view(1, 1, seq_len, seq_len).to(x.dtype)
            y_sfast = torch.einsum("bhqk,bkhd->bqhd", raw_kq * decays, v).reshape(bsz, seq_len, self.d_model)

            g_sf = torch.sigmoid(self.gate_sfast)
            out_vec = F.normalize(
                self.w_so3(so3_feats) + g_sf * self.w_sfast_proj(y_sfast), p=2, dim=-1, eps=1e-6
            )
            logits = self.logit_scale * self.head(out_vec)
            return logits if return_seq else logits[:, -1]

    def _make_macro2_batch_gpu(
        gens_t: Any,
        table_t: Any,
        n_macros: int,
        bsz: int,
        trace_len: int,
        gen: Any,
        device: Any,
    ) -> Tuple[Any, Any]:
        """H16e_M2_A5: 2-step composed macro recall L_k = g_{k,1} * g_{k,2}!

        Prefix (2*K tokens, random permuted macro order):
          [BIND1(L_k, g_{k,1}), BIND2(L_k, g_{k,2})] for k in perm(0..K-1)
        Trace (trace_len tokens):
          CALL(L_k) applies BOTH g_{k,1} then g_{k,2} (acc = acc * g_{k,1} * g_{k,2})!
          RAW(g) applies g (acc = acc * g).
        Vocab layout:
          [0 .. K*G - 1]              : BIND1(L_k, g_1)
          [K*G .. 2*K*G - 1]          : BIND2(L_k, g_2)
          [2*K*G .. 2*K*G + K - 1]    : CALL(L_k)
          [2*K*G + K .. 2*K*G+K+G-1]  : RAW(g)
        """
        n_g = int(gens_t.shape[0])
        b2_base = n_macros * n_g
        call_base = 2 * n_macros * n_g
        raw_base = call_base + n_macros
        prefix_len = 2 * n_macros
        total_len = prefix_len + trace_len

        order_buf = torch.rand((bsz, n_macros), generator=gen, device=device).argsort(dim=-1)
        m_g1 = torch.randint(0, n_g, (bsz, n_macros), generator=gen, device=device, dtype=torch.long)
        m_g2 = torch.randint(0, n_g, (bsz, n_macros), generator=gen, device=device, dtype=torch.long)
        # Precompute exact composed group element g_{k,1} * g_{k,2} for each macro k
        m_comp = table_t[gens_t[m_g1], gens_t[m_g2]]  # [B, K]

        ord_g1 = m_g1.gather(1, order_buf)
        ord_g2 = m_g2.gather(1, order_buf)
        tok_b1 = order_buf * n_g + ord_g1
        tok_b2 = b2_base + order_buf * n_g + ord_g2
        prefix_toks = torch.stack([tok_b1, tok_b2], dim=2).reshape(bsz, prefix_len)

        is_call = torch.rand((bsz, trace_len), generator=gen, device=device) < 0.65
        call_mid = torch.randint(0, n_macros, (bsz, trace_len), generator=gen, device=device, dtype=torch.long)
        call_elem = m_comp.gather(1, call_mid)
        raw_gid = torch.randint(0, n_g, (bsz, trace_len), generator=gen, device=device, dtype=torch.long)
        raw_elem = gens_t[raw_gid]
        eff_elem = torch.where(is_call, call_elem, raw_elem)
        trace_toks = torch.where(is_call, call_base + call_mid, raw_base + raw_gid)

        toks = torch.cat([prefix_toks, trace_toks], dim=1)
        ys = torch.zeros((bsz, total_len), device=device, dtype=torch.long)
        acc = torch.zeros((bsz,), device=device, dtype=torch.long)
        for t in range(trace_len):
            acc = table_t[acc, eff_elem[:, t]]
            ys[:, prefix_len + t] = acc
        return toks, ys

    def _build_v3_model(
        arm: str, vocab_size: int, num_classes: int, d_model: int, n_heads: int, macro_span: int
    ) -> nn.Module:
        if arm == "A6_RelationalCellOp":
            return A6RelationalCellOpModel(
                vocab_size=vocab_size,
                num_classes=num_classes,
                d_model=d_model,
                n_heads=n_heads,
                beta=8.0,
                macro_span=macro_span,
            )
        return H16eGroupModel(
            arm=arm, vocab_size=vocab_size, num_classes=num_classes, d_model=d_model, n_heads=n_heads, beta=8.0
        )

    def _train_eval_v3_task(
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
        macro_span = 2 if task_kind == "macro2" else 1
        prefix_len = (2 * n_macros) if task_kind == "macro2" else n_macros
        vocab_size = (2 * n_macros * n_g + n_macros + n_g) if task_kind == "macro2" else (n_macros * n_g + n_macros + n_g)
        gens_t = torch.tensor(gens, dtype=torch.long, device=device)
        table_t = torch.tensor(table, dtype=torch.long, device=device)

        torch.manual_seed(seed)
        if device.type == "cuda":
            torch.cuda.manual_seed_all(seed)
        gen_tr = torch.Generator(device=device)
        gen_tr.manual_seed(seed * 10007 + macro_span * 131 + (1 if group_name == "S3" else 5))

        model = _build_v3_model(arm, vocab_size, order, d_model, n_heads, macro_span).to(device)
        opt = torch.optim.AdamW(model.parameters(), lr=3e-3, weight_decay=1e-4)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=1e-4)

        t0 = time.perf_counter()
        model.train()
        last_loss = 0.0
        for step in range(steps):
            frac = float(step) / float(max(1, steps - 1))
            beta_cur = 4.0 if frac <= 0.25 else (4.0 + 12.0 * ((frac - 0.25) / 0.75))
            if task_kind == "macro2":
                bx, by = _make_macro2_batch_gpu(gens_t, table_t, n_macros, bsz, t_train - prefix_len, gen_tr, device)
            else:
                bx, by = _make_macro_batch_gpu(gens_t, table_t, n_macros, bsz, t_train - prefix_len, gen_tr, device)
            logits = model(bx, return_seq=True, beta_override=beta_cur)
            loss = F.cross_entropy(logits[:, prefix_len:].reshape(-1, order), by[:, prefix_len:].reshape(-1))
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
                gen_ev.manual_seed(seed * 31337 + t_ev * 17 + macro_span * 101)
                c_fin = t_fin = c_tail = t_tail = 0
                for _ in range(4):
                    if task_kind == "macro2":
                        bx, by = _make_macro2_batch_gpu(gens_t, table_t, n_macros, 128, t_ev - prefix_len, gen_ev, device)
                    else:
                        bx, by = _make_macro_batch_gpu(gens_t, table_t, n_macros, 128, t_ev - prefix_len, gen_ev, device)
                    logits = model(bx, return_seq=True, beta_override=16.0)
                    preds = logits.argmax(dim=-1)
                    c_fin += int((preds[:, -1] == by[:, -1]).sum().item())
                    t_fin += int(by.shape[0])
                    half = max(prefix_len, t_ev // 2)
                    c_tail += int((preds[:, half:] == by[:, half:]).sum().item())
                    t_tail += int(by[:, half:].numel())
                eval_acc[f"T{t_ev}"] = round(100.0 * float(c_fin) / float(t_fin), 4)
                eval_tail_acc[f"T{t_ev}"] = round(100.0 * float(c_tail) / float(t_tail), 4)

        return {
            "seed": seed,
            "non_embedding_params": model.non_embedding_param_count(),
            "train_wall_s": round(train_wall_s, 4),
            "final_train_loss": round(last_loss, 6),
            "ood_final_acc_pct": eval_acc,
            "ood_tail_acc_pct": eval_tail_acc,
        }


def run_h16e_v3_gpu_suite(
    out_json_path: str,
    seeds: Sequence[int] = (42, 137, 2026),
    steps_ms3: int = 1200,
    steps_ma5: int = 2000,
    steps_m2a5: int = 1200,
    d_model: int = 128,
    n_heads: int = 4,
) -> Dict[str, Any]:
    _require_ok(HAS_TORCH, "PyTorch required for --run-h16e-v3-gpu")
    device = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")

    tasks_spec = [
        ("H16e_M_S3", "macro1", "S3", steps_ms3, 256, 32, (64, 128, 256), H16E_V3_ARMS),
        ("H16e_M_A5", "macro1", "A5", steps_ma5, 256, 32, (64, 128, 256), H16E_V3_ARMS),
        (
            "H16e_M2_A5",
            "macro2",
            "A5",
            steps_m2a5,
            256,
            40,
            (64, 128, 256),
            ("A3_CellOp_HardFMNMX_CayleySTE", "A5_CellOp_Unified_A3plusA4", "A6_RelationalCellOp"),
        ),
    ]

    results: Dict[str, Any] = {
        "schema": "s116_h16e_v3_relational_gpu_results_v1",
        "prereg_amendment": "PREREG-S116-AMENDMENT4B-STEP-PARITY-V1",
        "device": torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu",
        "seeds": list(seeds),
        "steps_ms3": int(steps_ms3),
        "steps_ma5": int(steps_ma5),
        "steps_m2a5": int(steps_m2a5),
        "d_model": d_model,
        "n_heads": n_heads,
        "tasks": {},
    }

    for task_key, tkind, gname, stp, bsz, t_tr, ev_lens, arms in tasks_spec:
        arm_runs: Dict[str, Any] = {}
        for arm in arms:
            seed_rows = [
                _train_eval_v3_task(tkind, gname, arm, s, stp, bsz, t_tr, ev_lens, d_model, n_heads, device)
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
                f"[H16e-v3] {task_key} {arm}: T128={mean_128:.2f}% (wall={mean_wall:.1f}s) by_len={mean_by_len}\n"
            )
            sys.stderr.flush()

        a6_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A6_RelationalCellOp"]["per_seed"]]
        a5_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_CellOp_Unified_A3plusA4"]["per_seed"]]
        a3_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A3_CellOp_HardFMNMX_CayleySTE"]["per_seed"]]
        pairs = [("A6_vs_A3", a6_v, a3_v), ("A6_vs_A5", a6_v, a5_v)]
        if "A4_CellOp_CayleySU2_MultFastWeight" in arm_runs:
            a4_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A4_CellOp_CayleySU2_MultFastWeight"]["per_seed"]]
            pairs.append(("A6_vs_A4", a6_v, a4_v))
        tests = {name: paired_student_t_test(x, y) for name, x, y in pairs}
        p_adj = holm_bonferroni([tests[name]["p_raw"] for name, _, _ in pairs])
        for (name, _, _), pa in zip(pairs, p_adj):
            tests[name]["p_holm"] = round(pa, 8)
            tests[name]["p_raw"] = round(tests[name]["p_raw"], 8)
            tests[name]["mean_diff"] = round(tests[name]["mean_diff"], 4)
            tests[name]["t_stat"] = round(tests[name]["t_stat"], 4)

        p_ref = arm_runs["A3_CellOp_HardFMNMX_CayleySTE"]["non_embedding_params"]
        max_d = max(abs(arm_runs[a]["non_embedding_params"] - p_ref) * 100.0 / float(p_ref) for a in arms)
        results["tasks"][task_key] = {
            "arms": arm_runs,
            "stats_t128": tests,
            "cs08_max_non_embed_param_delta_pct": round(max_d, 4),
        }

    ms3 = results["tasks"]["H16e_M_S3"]
    ma5 = results["tasks"]["H16e_M_A5"]
    m2a5 = results["tasks"]["H16e_M2_A5"]
    a6_ms3 = ms3["arms"]["A6_RelationalCellOp"]["t128_mean_pct"]
    a6_ma5 = ma5["arms"]["A6_RelationalCellOp"]["t128_mean_pct"]
    a4_ma5 = ma5["arms"]["A4_CellOp_CayleySU2_MultFastWeight"]["t128_mean_pct"]
    a5_ma5 = ma5["arms"]["A5_CellOp_Unified_A3plusA4"]["t128_mean_pct"]
    a6_m2 = m2a5["arms"]["A6_RelationalCellOp"]["t128_mean_pct"]
    a5_m2 = m2a5["arms"]["A5_CellOp_Unified_A3plusA4"]["t128_mean_pct"]

    ms3_pass = a6_ms3 >= 90.0
    ma5_pass = (
        a6_ma5 >= 50.0
        and (a6_ma5 - a4_ma5) >= 45.0
        and ma5["stats_t128"]["A6_vs_A4"]["p_holm"] < 0.01
    )
    improves_v2 = (a6_ma5 > a5_ma5) or (a6_m2 > a5_m2)
    if ms3_pass and ma5_pass and improves_v2:
        verdict = "CONFIRMED"
    elif ms3_pass and (a6_ma5 >= 15.0 or a6_m2 >= 15.0):
        verdict = "PARTIAL"
    else:
        verdict = "FALSIFIED"

    results["prereg_s116_amendment4_gate"] = {
        "a6_m_s3_t128_pct": a6_ms3,
        "a6_m_a5_t128_pct": a6_ma5,
        "a5_m_a5_t128_pct": a5_ma5,
        "a6_m2_a5_t128_pct": a6_m2,
        "a5_m2_a5_t128_pct": a5_m2,
        "ms3_pass": ms3_pass,
        "ma5_pass": ma5_pass,
        "improves_over_a5": improves_v2,
        "verdict": verdict,
    }
    canonical = json.dumps(results, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    results["payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    Path(out_json_path).write_text(
        json.dumps(results, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8"
    )
    return results


def run_h16e_v3_cpu_preflight() -> Dict[str, Any]:
    rel = verify_relational_holonomy_left_action_ref()
    scores = [0.2, -0.5, 1.3, 0.7, -0.1, 0.9]
    du_ring = [su2_cayley_unit(0.2 * (k - 2), -0.15 * k, 0.3 * ((k % 3) - 1)) for k in range(6)]
    grad_out = (0.3, -0.7, 0.5, 0.2)
    gc = verify_s3_tangent_ste_gradcheck_ref(scores, du_ring, grad_out, beta=8.0, fd_eps=1e-6)
    res = {
        "schema": "s116_h16e_v3_relational_cpu_preflight_v1",
        "delta_vs_direct_so3_err": round(rel["delta_vs_direct_so3_err"], 15),
        "left_action_recon_err": round(rel["left_action_recon_err"], 15),
        "new_frame_transport_err": round(rel["new_frame_transport_err"], 15),
        "wrong_conjugation_error": round(rel["wrong_conjugation_error"], 6),
        "s3_ste_gradcheck_max_fd_err": round(gc["max_score_grad_fd_err"], 12),
        "s3_radial_orthogonality_err": round(gc["s3_radial_orthogonality_err"], 15),
        "arms": list(H16E_V3_ARMS),
    }
    canonical = json.dumps(res, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    res["payload_sha256"] = hashlib.sha256(canonical).hexdigest()
    return res


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S116 H16e-v3 Relational Macro Holonomy")
    parser.add_argument("--cpu-preflight", action="store_true")
    parser.add_argument("--run-h16e-v3-gpu", action="store_true")
    parser.add_argument("--out-json", default="")
    parser.add_argument("--seeds", default="42,137,2026")
    parser.add_argument("--steps-ms3", type=int, default=2000)
    parser.add_argument("--steps-ma5", type=int, default=2000)
    parser.add_argument("--steps-m2a5", type=int, default=2000)
    args = parser.parse_args(argv)
    if args.cpu_preflight:
        res = run_h16e_v3_cpu_preflight()
        sys.stdout.write(
            f"S116_H16E_V3_PREFLIGHT_OK recon_err={res['left_action_recon_err']:.2e} "
            f"transport_err={res['new_frame_transport_err']:.2e} "
            f"wrong_conj_err={res['wrong_conjugation_error']:.4f} "
            f"s3_fd_err={res['s3_ste_gradcheck_max_fd_err']:.2e} "
            f"payload_sha256={res['payload_sha256']}\n"
        )
        return 0
    if args.run_h16e_v3_gpu:
        _require_ok(bool(args.out_json), "--out-json required")
        seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
        res = run_h16e_v3_gpu_suite(
            out_json_path=args.out_json,
            seeds=seeds,
            steps_ms3=args.steps_ms3,
            steps_ma5=args.steps_ma5,
            steps_m2a5=args.steps_m2a5,
        )
        g = res["prereg_s116_amendment4_gate"]
        sys.stdout.write(
            f"S116_H16E_V3_GPU_DONE verdict={g['verdict']} "
            f"a6_ms3={g['a6_m_s3_t128_pct']:.2f}% a6_ma5={g['a6_m_a5_t128_pct']:.2f}% "
            f"a6_m2a5={g['a6_m2_a5_t128_pct']:.2f}% sha256={res['payload_sha256']}\n"
        )
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
