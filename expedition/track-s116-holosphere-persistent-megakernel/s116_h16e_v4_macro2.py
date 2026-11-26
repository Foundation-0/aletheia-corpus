#!/usr/bin/env python3
"""Track S116 `H16e-v4b` (`S116-OBS-06`): Associative Prefix-First Post-Cayley `V_ring` Macro Composition.

Strictly neutral public naming (`0` collaborator handles in filenames, schemas, or arm IDs).
Compares 3 `CS-08 <= 0.5%` parameter-matched arms across `H16e_M_S3`, `H16e_M_A5`, `H16e_M2_A5`,
and `H16e_W_A5`:
  1. `A5_Baseline`: pre-Cayley `V_ring`, convex gate `(1 - g_kv)*x + g_kv*W_mem(y_kv)`, standard init.
  2. `A5_NullAcute`: learned null key `k_0` (`v_0 = 0`) + additive null-slot gate
     `norm(x + g_kv * W_mem(y_kv))` + acute `C_10^+` basin init (`sigma_max(W_cayley) == tan(pi/10)`).
  3. `A5_PostCayley_PrefixFirst`: runs the `O(log T)` associative `CayleySU2` prefix scan FIRST
     (`U_pre[t] = dq_0 * ... * dq_t`), taps exact gauge-invariant multi-span post-Cayley
     `SO(3)` descriptors (`Delta_U^(1) = conj(U_pre[t-1]) * U_pre[t]` and
     `Delta_U^(2) = conj(U_pre[t-2]) * U_pre[t]`, zero sequential token loops, exact `0.0`
     causality leak!) into feature-space `V_ring`, retrieves via `HardFMNMX` with null key
     `k_0` (`v_0 = 0`) + additive `x + g_kv * W_mem(y_kv)`, and applies a learned token-level
     step-magnitude gate `g_step = sigmoid(W_step(x))` before the Stage-2 associative scan.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s116_h16e_fmnmx_ste import (
    HAS_TORCH,
    S116H16eError,
    _require_ok,
    build_group_generators,
    holm_bonferroni,
    paired_student_t_test,
)

if HAS_TORCH:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from s116_h16e_fmnmx_ste import (
        H16eGroupModel,
        HardFMNMXAttentionSTE,
        _make_macro_batch_gpu,
        _make_word_batch_gpu,
        _torch_parallel_su2_prefix_scan,
        _torch_q_mul,
        torch_su2_to_so3_9d,
    )
    from s116_h16e_v3_relational import _make_macro2_batch_gpu, _torch_q_conj


TAN_PI_10 = math.tan(math.pi / 10.0)
TAN_PI_5 = math.tan(math.pi / 5.0)
ACUTE_BIAS_SCALE = 0.5 * TAN_PI_10

MACRO2_ARMS = (
    "A5_Baseline",
    "A5_NullAcute",
    "A5_PostCayley_PrefixFirst",
)

MACRO2_TASK_SPECS: Tuple[Tuple[str, int, int], ...] = (
    ("H16e_M_S3", 8 * 4 + 8 + 4, 6),
    ("H16e_M_A5", 8 * 5 + 8 + 5, 60),
    ("H16e_M2_A5", 2 * 8 * 5 + 8 + 5, 60),
    ("H16e_W_A5", 5, 60),
)


def _analytical_d_so3(arm: str, d_model: int, num_classes: int) -> int:
    _require_ok(arm in MACRO2_ARMS, f"Unknown arm: {arm!r}")
    _require_ok(d_model % 4 == 0 and d_model >= 16, f"Invalid d_model: {d_model}")
    _require_ok(num_classes >= 2, f"Invalid num_classes: {num_classes}")
    n_q = d_model // 4
    so3_dim = n_q * 9
    target_tail = d_model * d_model + d_model * num_classes
    if arm == "A5_Baseline":
        extra = d_model + 2
    elif arm == "A5_NullAcute":
        extra = (d_model + 2) + d_model
    else:
        # + null_key (d) + w_span (d+1) + w_post_spinor (n_q*9*4) + post_gate (1) + w_step (d+1)
        extra = (d_model + 2) + d_model + (d_model + 1) + (n_q * 9 * 4) + 1 + (d_model + 1)
    return max(16, int(round((target_tail - extra) / float(so3_dim + d_model + num_classes))))


def analytical_non_embedding_params(arm: str, d_model: int, n_heads: int, num_classes: int) -> int:
    _require_ok(d_model % (4 * n_heads) == 0, "d_model must be multiple of 4*n_heads")
    n_q = d_model // 4
    so3_dim = n_q * 9
    d_so3 = _analytical_d_so3(arm, d_model, num_classes)
    total = (
        4 * d_model * d_model
        + d_model * (3 * n_q)
        + (3 * n_q)
        + n_heads
        + 1
        + (d_model + 1)
        + so3_dim * d_so3
        + d_model * d_so3
        + 1
        + d_so3 * num_classes
    )
    if arm in ("A5_NullAcute", "A5_PostCayley_PrefixFirst"):
        total += d_model
    if arm == "A5_PostCayley_PrefixFirst":
        total += (d_model + 1) + (n_q * 9 * 4) + 1 + (d_model + 1)
    return int(total)


def compute_macro2_budget_report(d_model: int = 128, n_heads: int = 4) -> Dict[str, Any]:
    tasks: Dict[str, Any] = {}
    all_pass = True
    for tname, vocab_size, num_classes in MACRO2_TASK_SPECS:
        ref_p = analytical_non_embedding_params("A5_Baseline", d_model, n_heads, num_classes)
        arms_info: Dict[str, Any] = {}
        max_delta = 0.0
        for arm in MACRO2_ARMS:
            p = analytical_non_embedding_params(arm, d_model, n_heads, num_classes)
            delta = abs(p - ref_p) * 100.0 / float(ref_p)
            max_delta = max(max_delta, delta)
            arms_info[arm] = {
                "d_so3": _analytical_d_so3(arm, d_model, num_classes),
                "non_embedding_params": p,
                "delta_vs_a5_baseline_pct": round(delta, 4),
            }
        passed = max_delta <= 0.5
        if not passed:
            all_pass = False
        tasks[tname] = {
            "vocab_size": vocab_size,
            "num_classes": num_classes,
            "arms": arms_info,
            "cs08_max_delta_pct": round(max_delta, 4),
            "cs08_pass": passed,
        }
    report: Dict[str, Any] = {
        "schema": "s116_h16e_v4_macro2_budget_v1",
        "d_model": d_model,
        "n_heads": n_heads,
        "tan_pi_10": round(TAN_PI_10, 10),
        "tan_pi_5": round(TAN_PI_5, 10),
        "acute_bias_scale": round(ACUTE_BIAS_SCALE, 10),
        "all_cs08_pass": all_pass,
        "tasks": tasks,
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    report["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return report


if HAS_TORCH:

    class AcuteCayleySU2Head(nn.Module):
        """Acute C_10^+ basin Cayley head: sigma_max(W) == tan(pi/10), ||b_f|| == 0.5*tan(pi/10)."""

        def __init__(self, d_in: int, n_spinors: int, r_max: float = 1.5) -> None:
            super().__init__()
            self.n_spinors = n_spinors
            self.inv_rmax2 = 1.0 / (r_max * r_max)
            self.proj_w = nn.Linear(d_in, n_spinors * 3, bias=True)
            with torch.no_grad():
                nn.init.orthogonal_(self.proj_w.weight, gain=1.0)
                s_max = float(torch.linalg.svdvals(self.proj_w.weight)[0].item())
                if s_max > 0.0:
                    self.proj_w.weight.mul_(TAN_PI_10 / s_max)
                phi_g = math.pi * (3.0 - math.sqrt(5.0))
                bias = torch.zeros(n_spinors, 3)
                for i in range(n_spinors):
                    y = 1.0 - (2.0 * (i + 0.5)) / float(n_spinors)
                    r = math.sqrt(max(0.0, 1.0 - y * y))
                    theta = phi_g * float(i)
                    bias[i, 0] = math.cos(theta) * r * ACUTE_BIAS_SCALE
                    bias[i, 1] = y * ACUTE_BIAS_SCALE
                    bias[i, 2] = math.sin(theta) * r * ACUTE_BIAS_SCALE
                self.proj_w.bias.copy_(bias.view(-1))

        def compute_bounded_w(self, x: torch.Tensor) -> torch.Tensor:
            raw_w = self.proj_w(x).unflatten(-1, (self.n_spinors, 3))
            raw_w2 = (raw_w * raw_w).sum(dim=-1, keepdim=True)
            return raw_w * torch.rsqrt(1.0 + raw_w2 * self.inv_rmax2)

        def forward(self, x: torch.Tensor, scale: Optional[torch.Tensor] = None) -> torch.Tensor:
            w = self.compute_bounded_w(x)
            if scale is not None:
                w = w * scale
            w2 = (w * w).sum(dim=-1, keepdim=True)
            inv = 1.0 / (1.0 + w2)
            return torch.cat([(1.0 - w2) * inv, (2.0 * inv) * w], dim=-1)


    class PrefixFirstMacro2Model(nn.Module):
        """CS-08 <= 0.5% `A5_NullAcute` and `A5_PostCayley_PrefixFirst` unified CellOp."""

        def __init__(
            self,
            arm: str,
            vocab_size: int,
            num_classes: int,
            d_model: int = 128,
            n_heads: int = 4,
            beta: float = 8.0,
        ) -> None:
            super().__init__()
            _require_ok(arm in ("A5_NullAcute", "A5_PostCayley_PrefixFirst"), f"Invalid arm: {arm!r}")
            _require_ok(d_model % (4 * n_heads) == 0, "d_model must be multiple of 4*n_heads")
            self.arm = arm
            self.use_prefix_first = (arm == "A5_PostCayley_PrefixFirst")
            self.vocab_size = vocab_size
            self.num_classes = num_classes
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
            self.cayley_head = AcuteCayleySU2Head(d_model, self.n_q, r_max=1.5)
            self.decay_logit = nn.Parameter(torch.zeros(n_heads, 1))
            self.logit_scale = nn.Parameter(torch.tensor(math.sqrt(float(d_model))))

            self.null_key = nn.Parameter(torch.randn(1, n_heads, 1, self.d_head) * 0.1)
            self.w_gate_kv = nn.Linear(d_model, 1, bias=True)
            nn.init.zeros_(self.w_gate_kv.weight)
            nn.init.constant_(self.w_gate_kv.bias, -1.0)

            if self.use_prefix_first:
                # Associative prefix-first multi-span post-Cayley V_ring selector + token step-nulling gate
                self.w_span = nn.Linear(d_model, 1, bias=True)
                nn.init.zeros_(self.w_span.weight)
                nn.init.zeros_(self.w_span.bias)
                self.w_post_spinor = nn.Parameter(torch.empty(self.n_q, 9, 4))
                nn.init.normal_(self.w_post_spinor, mean=0.0, std=1.0 / math.sqrt(9.0))
                self.post_gate = nn.Parameter(torch.tensor(0.0))
                self.w_step = nn.Linear(d_model, 1, bias=True)
                nn.init.zeros_(self.w_step.weight)
                nn.init.constant_(self.w_step.bias, 1.5)  # starts near active (~0.82); BIND tokens can suppress -> 0!

            so3_dim = self.n_q * 9
            d_so3 = _analytical_d_so3(arm, d_model, num_classes)
            self.w_so3 = nn.Linear(so3_dim, d_so3, bias=False)
            self.w_sfast_proj = nn.Linear(d_model, d_so3, bias=False)
            self.gate_sfast = nn.Parameter(torch.tensor(-2.0))
            self.head = nn.Linear(d_so3, num_classes, bias=False)

        def non_embedding_param_count(self) -> int:
            return sum(p.numel() for name, p in self.named_parameters() if not name.startswith("embed."))

        def compute_v_ring_flat(self, x: torch.Tensor) -> torch.Tensor:
            """Associative O(log T) CayleySU2 prefix scan FIRST -> strictly causal post-Cayley V_ring tap."""
            bsz, seq_len, _ = x.shape
            v_pre = F.normalize(self.w_v(x), p=2, dim=-1, eps=1e-6)
            if not self.use_prefix_first:
                return v_pre

            # 1. Associative O(log T) prefix scan FIRST: U_pre[t] = dq_0 * ... * dq_t (0 sequential Python loops!)
            dq_1 = self.cayley_head(v_pre)  # [B, T, n_q, 4]
            u_pre = _torch_parallel_su2_prefix_scan(dq_1)  # [B, T, n_q, 4]

            # 2. Exact gauge-invariant relative 1-step & 2-step holonomies off the associative prefix scan:
            #    Delta_U^(1)[t] = conj(U_pre[t-1]) * U_pre[t] == dq_1[t]
            #    Delta_U^(2)[t] = conj(U_pre[t-2]) * U_pre[t] == dq_1[t-1] * dq_1[t] (exact 2-step g_1 * g_2!)
            u_id1 = torch.zeros(bsz, 1, self.n_q, 4, device=x.device, dtype=x.dtype)
            u_id1[..., 0] = 1.0
            u_id2 = torch.zeros(bsz, 2, self.n_q, 4, device=x.device, dtype=x.dtype)
            u_id2[..., 0] = 1.0
            u_prev1 = torch.cat([u_id1, u_pre[:, :-1]], dim=1) if seq_len > 1 else u_id1[:, :seq_len]
            u_prev2 = torch.cat([u_id2, u_pre[:, :-2]], dim=1) if seq_len > 2 else u_id2[:, :seq_len]

            du1 = F.normalize(_torch_q_mul(_torch_q_conj(u_prev1), u_pre), p=2, dim=-1, eps=1e-6)
            du2 = F.normalize(_torch_q_mul(_torch_q_conj(u_prev2), u_pre), p=2, dim=-1, eps=1e-6)

            # 3. Blend ±I-invariant SO(3) representations via learned span gate c_t -> per-spinor V_ring write!
            c_span = torch.sigmoid(self.w_span(x)).view(bsz, seq_len, 1, 1)
            so3_post = (1.0 - c_span) * torch_su2_to_so3_9d(du1) + c_span * torch_su2_to_so3_9d(du2)
            post_vec = torch.einsum("btfi,fio->btfo", so3_post, self.w_post_spinor).reshape(bsz, seq_len, self.d_model)
            g_post = torch.sigmoid(self.post_gate)
            return F.normalize(v_pre + g_post * post_vec, p=2, dim=-1, eps=1e-6)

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
            v_flat = self.compute_v_ring_flat(x)
            v = v_flat.view(bsz, seq_len, self.n_heads, self.d_head)

            idx_t = torch.arange(seq_len, device=x.device)
            causal_ok = idx_t.unsqueeze(0) <= idx_t.unsqueeze(1)
            if kv_window is not None and kv_window < seq_len:
                causal_ok = causal_ok & ((idx_t.unsqueeze(1) - idx_t.unsqueeze(0)) < kv_window)

            raw_kq = torch.einsum("bqhd,bkhd->bhqk", q, k) / math.sqrt(float(self.d_head))
            tok_scores = raw_kq.masked_fill(~causal_ok.view(1, 1, seq_len, seq_len), float("-inf"))

            k0 = F.normalize(self.null_key, p=2, dim=-1, eps=1e-6)
            null_score = torch.einsum("bqhd,ahkd->bhqk", q, k0) / math.sqrt(float(self.d_head))
            scores_aug = torch.cat([null_score, tok_scores], dim=-1)
            v_zero = torch.zeros(bsz, self.n_heads, 1, self.d_head, device=x.device, dtype=x.dtype)
            v_ring_aug = torch.cat([v_zero, v.permute(0, 2, 1, 3)], dim=2)

            ret, _ = HardFMNMXAttentionSTE.apply(scores_aug, v_ring_aug, cur_beta, 0.25)
            y_mem = ret.permute(0, 2, 1, 3).reshape(bsz, seq_len, self.d_model)

            g_kv = torch.sigmoid(self.w_gate_kv(x))
            h_gen = F.normalize(x + g_kv * self.w_mem_out(y_mem), p=2, dim=-1, eps=1e-6)

            step_scale = torch.sigmoid(self.w_step(x)).view(bsz, seq_len, 1, 1) if self.use_prefix_first else None
            du = self.cayley_head(h_gen, scale=step_scale)
            u_path = _torch_parallel_su2_prefix_scan(du)
            so3_feats = torch_su2_to_so3_9d(u_path).reshape(bsz, seq_len, self.n_q * 9)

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


    def build_macro2_model(
        arm: str,
        vocab_size: int,
        num_classes: int,
        d_model: int = 128,
        n_heads: int = 4,
        beta: float = 8.0,
    ) -> nn.Module:
        _require_ok(arm in MACRO2_ARMS, f"Unknown arm: {arm!r}")
        if arm == "A5_Baseline":
            return H16eGroupModel(
                arm="A5_CellOp_Unified_A3plusA4",
                vocab_size=vocab_size,
                num_classes=num_classes,
                d_model=d_model,
                n_heads=n_heads,
                beta=beta,
            )
        return PrefixFirstMacro2Model(
            arm=arm,
            vocab_size=vocab_size,
            num_classes=num_classes,
            d_model=d_model,
            n_heads=n_heads,
            beta=beta,
        )


    def verify_macro2_cpu_invariants(d_model: int = 128, n_heads: int = 4) -> Dict[str, Any]:
        dev = torch.device("cpu")
        torch.manual_seed(42)
        m_pf = build_macro2_model("A5_PostCayley_PrefixFirst", 93, 60, d_model=d_model, n_heads=n_heads).to(dev)
        m_pf.eval()
        gen_c = torch.Generator(device=dev)
        gen_c.manual_seed(98765)
        toks_a = torch.randint(0, 93, (4, 24), generator=gen_c, device=dev)
        toks_b = toks_a.clone()
        cut = 11
        toks_b[:, cut + 1 :] = (toks_b[:, cut + 1 :] + 19) % 93
        with torch.no_grad():
            xa = F.normalize(m_pf.embed(toks_a), p=2, dim=-1, eps=1e-6)
            xb = F.normalize(m_pf.embed(toks_b), p=2, dim=-1, eps=1e-6)
            vring_leak = float((m_pf.compute_v_ring_flat(xa)[:, : cut + 1] - m_pf.compute_v_ring_flat(xb)[:, : cut + 1]).abs().max().item())
            logit_leak = float((m_pf(toks_a, return_seq=True)[:, : cut + 1] - m_pf(toks_b, return_seq=True)[:, : cut + 1]).abs().max().item())
            # Also verify exact algebraic Delta_U^(2) == dq_1[t-1] * dq_1[t] from associative prefix scan!
            v_pre = F.normalize(m_pf.w_v(xa), p=2, dim=-1, eps=1e-6)
            dq_1 = m_pf.cayley_head(v_pre)
            u_pre = _torch_parallel_su2_prefix_scan(dq_1)
            du2_from_prefix = F.normalize(_torch_q_mul(_torch_q_conj(u_pre[:, :-2]), u_pre[:, 2:]), p=2, dim=-1, eps=1e-6)
            du2_direct = F.normalize(_torch_q_mul(dq_1[:, 1:-1], dq_1[:, 2:]), p=2, dim=-1, eps=1e-6)
            du2_so3_err = float((torch_su2_to_so3_9d(du2_from_prefix) - torch_su2_to_so3_9d(du2_direct)).abs().max().item())
        _require_ok(vring_leak == 0.0, f"V_ring causality leak: {vring_leak}")
        _require_ok(logit_leak == 0.0, f"Logit causality leak: {logit_leak}")
        _require_ok(du2_so3_err <= 1e-4, f"Prefix-scan Delta_U^(2) SO(3) err too high: {du2_so3_err}")

        cs08_live: Dict[str, Any] = {}
        for tname, vocab_size, num_classes in MACRO2_TASK_SPECS:
            cnts: Dict[str, int] = {}
            for arm in MACRO2_ARMS:
                torch.manual_seed(42)
                mod = build_macro2_model(arm, vocab_size, num_classes, d_model=d_model, n_heads=n_heads)
                actual = mod.non_embedding_param_count()
                expected = analytical_non_embedding_params(arm, d_model, n_heads, num_classes)
                _require_ok(actual == expected, f"Analytical mismatch {tname}/{arm}: {actual} != {expected}")
                cnts[arm] = actual
            ref_p = cnts["A5_Baseline"]
            md = max(abs(v - ref_p) * 100.0 / float(ref_p) for v in cnts.values())
            _require_ok(md <= 0.5, f"CS-08 violation on {tname}: {md:.4f}%")
            cs08_live[tname] = {"counts": cnts, "max_delta_pct": round(md, 4)}

        max_w_norm = 0.0
        max_sigma_err = 0.0
        acute_total = acute_ok = 0
        for arm in ("A5_NullAcute", "A5_PostCayley_PrefixFirst"):
            for seed in (7, 42, 137, 2026, 9999):
                torch.manual_seed(seed)
                mod = build_macro2_model(arm, 93, 60, d_model=d_model, n_heads=n_heads)
                s_max = float(torch.linalg.svdvals(mod.cayley_head.proj_w.weight)[0].item())
                max_sigma_err = max(max_sigma_err, abs(s_max - TAN_PI_10))
                all_toks = torch.arange(93, dtype=torch.long).unsqueeze(0)
                with torch.no_grad():
                    x_emb = F.normalize(mod.embed(all_toks), p=2, dim=-1, eps=1e-6)
                    w_norms = mod.cayley_head.compute_bounded_w(x_emb).norm(dim=-1)
                    max_w_norm = max(max_w_norm, float(w_norms.max().item()))
                    acute_total += int(w_norms.numel())
                    acute_ok += int((w_norms < TAN_PI_5).sum().item())
        _require_ok(max_sigma_err <= 1e-5 and acute_ok == acute_total and max_w_norm < TAN_PI_5, "Acute init failed")

        gens, table, order = build_group_generators("A5")
        gens_t = torch.tensor(gens, dtype=torch.long, device=dev)
        table_t = torch.tensor(table, dtype=torch.long, device=dev)
        smoke: Dict[str, Any] = {}
        for tkind, tname, t_len in (("macro1", "H16e_M_A5", 24), ("macro2", "H16e_M2_A5", 32)):
            prefix_len = 16 if tkind == "macro2" else 8
            vocab_size = (2 * 8 * len(gens) + 8 + len(gens)) if tkind == "macro2" else (8 * len(gens) + 8 + len(gens))
            arm_smoke: Dict[str, Any] = {}
            for arm in MACRO2_ARMS:
                torch.manual_seed(42)
                gen_s = torch.Generator(device=dev)
                gen_s.manual_seed(4201 + prefix_len)
                mod = build_macro2_model(arm, vocab_size, order, d_model=d_model, n_heads=n_heads).to(dev)
                opt = torch.optim.AdamW(mod.parameters(), lr=3e-3, weight_decay=1e-4)
                losses: List[float] = []
                for _ in range(2):
                    if tkind == "macro2":
                        bx, by = _make_macro2_batch_gpu(gens_t, table_t, 8, 16, t_len - prefix_len, gen_s, dev)
                    else:
                        bx, by = _make_macro_batch_gpu(gens_t, table_t, 8, 16, t_len - prefix_len, gen_s, dev)
                    logits = mod(bx, return_seq=True, beta_override=4.0)
                    loss = F.cross_entropy(logits[:, prefix_len:].reshape(-1, order), by[:, prefix_len:].reshape(-1))
                    opt.zero_grad(set_to_none=True)
                    loss.backward()
                    for pname, p in mod.named_parameters():
                        _require_ok(
                            p.grad is not None and bool(torch.isfinite(p.grad).all().item()),
                            f"Non-finite grad on {tname}/{arm}/{pname}",
                        )
                    torch.nn.utils.clip_grad_norm_(mod.parameters(), 1.0)
                    opt.step()
                    losses.append(round(float(loss.item()), 6))
                arm_smoke[arm] = {"losses_2step": losses, "all_grads_finite": True}
            smoke[tname] = arm_smoke

        res: Dict[str, Any] = {
            "schema": "s116_h16e_v4_macro2_cpu_smoke_v1",
            "vring_causality_leak": vring_leak,
            "logit_causality_leak": logit_leak,
            "prefix_du2_so3_max_err": round(du2_so3_err, 8),
            "cs08_live": cs08_live,
            "acute_init": {
                "max_sigma_err_vs_tan_pi_10": round(max_sigma_err, 9),
                "max_init_w_norm": round(max_w_norm, 6),
                "fraction_strictly_acute": round(float(acute_ok) / float(acute_total), 6),
                "tokens_spinors_checked": acute_total,
            },
            "smoke_2step_cpu": smoke,
        }
        canon = json.dumps(res, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
        res["payload_sha256"] = hashlib.sha256(canon).hexdigest()
        return res


    def _train_eval_macro2_task(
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
            prefix_len = 0
            vocab_size = n_g
        elif task_kind == "macro2":
            prefix_len = 2 * n_macros
            vocab_size = 2 * n_macros * n_g + n_macros + n_g
        else:
            prefix_len = n_macros
            vocab_size = n_macros * n_g + n_macros + n_g

        gens_t = torch.tensor(gens, dtype=torch.long, device=device)
        table_t = torch.tensor(table, dtype=torch.long, device=device)
        torch.manual_seed(seed)
        if device.type == "cuda":
            torch.cuda.manual_seed_all(seed)
        gen_tr = torch.Generator(device=device)
        kind_tag = 3 if task_kind == "macro2" else (2 if task_kind == "macro1" else 1)
        gen_tr.manual_seed(seed * 10007 + kind_tag * 131 + (1 if group_name == "S3" else 5))

        model = build_macro2_model(arm, vocab_size, order, d_model=d_model, n_heads=n_heads, beta=8.0).to(device)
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
            elif task_kind == "macro2":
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
                gen_ev.manual_seed(seed * 31337 + t_ev * 17 + kind_tag * 101)
                c_fin = t_fin = c_tail = t_tail = 0
                for _ in range(4):
                    if task_kind == "word":
                        bx, by = _make_word_batch_gpu(gens_t, table_t, 128, t_ev, gen_ev, device)
                    elif task_kind == "macro2":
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


    def run_macro2_gpu_suite(
        out_json_path: str,
        seeds: Sequence[int] = (42, 137, 2026),
        steps_ms3: int = 2000,
        steps_ma5: int = 2000,
        steps_m2a5: int = 2000,
        include_wa5: bool = True,
        d_model: int = 128,
        n_heads: int = 4,
    ) -> Dict[str, Any]:
        _require_ok(HAS_TORCH, "PyTorch required for --run-gpu")
        device = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
        tasks_spec: List[Tuple[str, str, str, int, int, int, Tuple[int, ...]]] = [
            ("H16e_M2_A5", "macro2", "A5", steps_m2a5, 256, 40, (64, 128, 256)),
            ("H16e_M_A5", "macro1", "A5", steps_ma5, 256, 32, (64, 128, 256)),
            ("H16e_M_S3", "macro1", "S3", steps_ms3, 256, 32, (64, 128, 256)),
        ]
        if include_wa5:
            tasks_spec.append(("H16e_W_A5", "word", "A5", steps_ma5, 256, 32, (64, 128, 256)))

        results: Dict[str, Any] = {
            "schema": "s116_h16e_v4_macro2_gpu_results_v1",
            "device": torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu",
            "seeds": list(seeds),
            "d_model": d_model,
            "n_heads": n_heads,
            "arms": list(MACRO2_ARMS),
            "tasks": {},
        }
        for task_key, tkind, gname, stp, bsz, t_tr, ev_lens in tasks_spec:
            arm_runs: Dict[str, Any] = {}
            for arm in MACRO2_ARMS:
                seed_rows = [
                    _train_eval_macro2_task(tkind, gname, arm, s, stp, bsz, t_tr, ev_lens, d_model, n_heads, device)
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
                    f"[H16e-v4b] {task_key} {arm}: T128={mean_128:.2f}% (wall={mean_wall:.1f}s) by_len={mean_by_len}\n"
                )
                sys.stderr.flush()

            b_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_Baseline"]["per_seed"]]
            na_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_NullAcute"]["per_seed"]]
            pf_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_PostCayley_PrefixFirst"]["per_seed"]]
            pairs = [
                ("NullAcute_vs_Base", na_v, b_v),
                ("PrefixFirst_vs_Base", pf_v, b_v),
                ("PrefixFirst_vs_NullAcute", pf_v, na_v),
            ]
            tests = {name: paired_student_t_test(x, y) for name, x, y in pairs}
            p_adj = holm_bonferroni([tests[name]["p_raw"] for name, _, _ in pairs])
            for (name, _, _), pa in zip(pairs, p_adj):
                tests[name]["p_holm"] = round(pa, 8)
                tests[name]["p_raw"] = round(tests[name]["p_raw"], 8)
                tests[name]["mean_diff"] = round(tests[name]["mean_diff"], 4)
                tests[name]["t_stat"] = round(tests[name]["t_stat"], 4)

            p_ref = arm_runs["A5_Baseline"]["non_embedding_params"]
            max_d = max(abs(arm_runs[a]["non_embedding_params"] - p_ref) * 100.0 / float(p_ref) for a in MACRO2_ARMS)
            results["tasks"][task_key] = {
                "arms": arm_runs,
                "stats_t128": tests,
                "cs08_max_non_embed_param_delta_pct": round(max_d, 4),
            }

        m2 = results["tasks"]["H16e_M2_A5"]
        pf_t64 = m2["arms"]["A5_PostCayley_PrefixFirst"]["mean_ood_final_acc_pct"]["T64"]
        pf_t128 = m2["arms"]["A5_PostCayley_PrefixFirst"]["mean_ood_final_acc_pct"]["T128"]
        b_t128 = m2["arms"]["A5_Baseline"]["mean_ood_final_acc_pct"]["T128"]
        p_m2 = m2["stats_t128"]["PrefixFirst_vs_Base"]["p_holm"]
        if pf_t64 >= 50.0 and pf_t128 >= 50.0 and b_t128 <= 5.0 and p_m2 < 0.05:
            m2_verdict = "CONFIRMED"
        elif (pf_t64 >= 15.0 or pf_t128 >= 15.0) and b_t128 <= 5.0:
            m2_verdict = "PARTIAL"
        else:
            m2_verdict = "FALSIFIED"
        results["prefix_first_m2_gate"] = {
            "pf_m2_t64": pf_t64,
            "pf_m2_t128": pf_t128,
            "base_m2_t128": b_t128,
            "p_holm": p_m2,
            "verdict": m2_verdict,
        }
        canon = json.dumps(results, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
        results["payload_sha256"] = hashlib.sha256(canon).hexdigest()
        Path(out_json_path).write_text(json.dumps(results, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8")
        return results


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S116 H16e-v4b Prefix-First Post-Cayley Macro2 Suite")
    parser.add_argument("--budget-json", action="store_true")
    parser.add_argument("--cpu-smoke", action="store_true")
    parser.add_argument("--run-gpu", action="store_true")
    parser.add_argument("--no-wa5", action="store_true")
    parser.add_argument("--out-json", default="")
    parser.add_argument("--seeds", default="42,137,2026")
    parser.add_argument("--steps-ms3", type=int, default=2000)
    parser.add_argument("--steps-ma5", type=int, default=2000)
    parser.add_argument("--steps-m2a5", type=int, default=2000)
    args = parser.parse_args(argv)
    if args.budget_json:
        rep = compute_macro2_budget_report()
        sys.stdout.write(json.dumps(rep, sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0
    if args.cpu_smoke:
        _require_ok(HAS_TORCH, "PyTorch required for --cpu-smoke")
        res = verify_macro2_cpu_invariants()
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0
    if args.run_gpu:
        _require_ok(HAS_TORCH, "PyTorch required for --run-gpu")
        _require_ok(bool(args.out_json), "--out-json required")
        seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
        res = run_macro2_gpu_suite(
            out_json_path=args.out_json,
            seeds=seeds,
            steps_ms3=args.steps_ms3,
            steps_ma5=args.steps_ma5,
            steps_m2a5=args.steps_m2a5,
            include_wa5=(not args.no_wa5),
        )
        g = res["prefix_first_m2_gate"]
        sys.stdout.write(
            f"S116_H16E_V4B_MACRO2_DONE m2_verdict={g['verdict']} "
            f"pf_m2_t64={g['pf_m2_t64']:.2f}% pf_m2_t128={g['pf_m2_t128']:.2f}% sha256={res['payload_sha256']}\n"
        )
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
