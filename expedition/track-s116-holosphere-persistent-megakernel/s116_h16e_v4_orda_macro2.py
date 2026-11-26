#!/usr/bin/env python3
"""Track S116 `H16e-v4` (`EXP-Q27a/b/c`): `@orda-aska` 3-Fix `A5` Macro-Composition Ablation.

Compares 3 strict `CS-08 <= 0.5%` parameter-matched arms on `H16e_M_S3`, `H16e_M_A5`,
and 2-step composed `H16e_M2_A5` (plus optional `H16e_W_A5`):
  1. `A5_Baseline`: exact `A5_CellOp_Unified_A3plusA4` (pre-Cayley `V_ring`, convex gate
     `(1 - g_kv)*x + g_kv*W_mem(y_kv)`, standard `BoundedCayleySU2Head` init).
  2. `A5_Orda_NullAcute` (`EXP-Q27a + EXP-Q27b`):
     - Additive null-slot gating `x + g_kv * W_mem(y_kv)` with learned null key `k_0` (`v_0 = 0`)
       preserving exact unit tangent gain on non-retrieval steps.
     - Acute C_10^+ basin init (`sigma_max(W_cayley) = tan(pi/10) = 0.32492`, bias norm
       `0.5 * tan(pi/10)` -> guaranteed `||w|| < tan(pi/5) = 0.72654` across 100% of tokens/seeds).
  3. `A5_Orda_PostCayley` (`EXP-Q27a + EXP-Q27b + EXP-Q27c`):
     - Adds strictly causal post-Cayley `V_ring` write (`0.0` future leak) via learned carry gate
       `c_t = sigmoid(W_carry(x_t))` composing `q_post[t] = q_prev_gated[t] * dq_1[t]` and
       projecting exact ±I-invariant `SO(3)` matrix `R(q_post[t])` per spinor into `V_ring`,
       so `H16e_M2_A5` `CALL(L_k)` retrieves the evaluated 2-step composition `g_{k,1} * g_{k,2}`.

Pure-stdlib CLI (`--budget-json`) requires zero third-party packages and is bit-identical across
`-I -B`, `-I -O -B`, and `-I -B -W error`.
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
        BoundedCayleySU2Head,
        H16eGroupModel,
        HardFMNMXAttentionSTE,
        _make_macro_batch_gpu,
        _make_word_batch_gpu,
        _torch_parallel_su2_prefix_scan,
        _torch_q_mul,
        torch_su2_to_so3_9d,
    )
    from s116_h16e_v3_relational import _make_macro2_batch_gpu


TAN_PI_10 = math.tan(math.pi / 10.0)  # 0.3249196962329063 (Lean #46-#48 acute C_10^+ generator)
TAN_PI_5 = math.tan(math.pi / 5.0)    # 0.7265425280053609 (acute hemisphere boundary |q_0| >= phi/2)
ACUTE_BIAS_SCALE = 0.5 * TAN_PI_10    # 0.16245984811645316 -> ||raw_w|| <= 1.5*tan(pi/10) < tan(pi/5)!

H16E_V4_ARMS = (
    "A5_Baseline",
    "A5_Orda_NullAcute",
    "A5_Orda_PostCayley",
)

H16E_V4_TASK_SPECS: Tuple[Tuple[str, int, int], ...] = (
    # (task_name, vocab_size, num_classes)
    ("H16e_M_S3", 8 * 4 + 8 + 4, 6),
    ("H16e_M_A5", 8 * 5 + 8 + 5, 60),
    ("H16e_M2_A5", 2 * 8 * 5 + 8 + 5, 60),
    ("H16e_W_A5", 5, 60),
)


# ---------------------------------------------------------------------------
# 1. Pure-Stdlib Analytical CS-08 Parameter Budget (Zero Torch Needed)
# ---------------------------------------------------------------------------

def _analytical_d_so3(arm: str, d_model: int, num_classes: int) -> int:
    _require_ok(arm in H16E_V4_ARMS, f"Unknown H16e-v4 arm: {arm!r}")
    _require_ok(d_model % 4 == 0 and d_model >= 16, f"Invalid d_model: {d_model}")
    _require_ok(num_classes >= 2, f"Invalid num_classes: {num_classes}")
    n_q = d_model // 4
    so3_dim = n_q * 9
    target_tail = d_model * d_model + d_model * num_classes
    if arm == "A5_Baseline":
        extra = d_model + 2  # w_gate_kv (d+1) + gate_sfast (1)
    elif arm == "A5_Orda_NullAcute":
        extra = (d_model + 2) + d_model  # + null_key (d_model)
    else:
        # + null_key (d_model) + w_carry (d_model+1) + w_post_spinor (n_q * 9 * 4) + post_gate (1)
        extra = (d_model + 2) + d_model + (d_model + 1) + (n_q * 9 * 4) + 1
    denom = float(so3_dim + d_model + num_classes)
    return max(16, int(round((target_tail - extra) / denom)))


def analytical_non_embedding_params(arm: str, d_model: int, n_heads: int, num_classes: int) -> int:
    """Exact closed-form non-embedding parameter count matching instantiated nn.Module."""
    _require_ok(d_model % (4 * n_heads) == 0, "d_model must be multiple of 4*n_heads")
    n_q = d_model // 4
    so3_dim = n_q * 9
    d_so3 = _analytical_d_so3(arm, d_model, num_classes)
    # Shared core: w_q, w_k, w_v, w_mem_out (4 * d^2), cayley_head (d*3*n_q + 3*n_q),
    # decay_logit (n_heads), logit_scale (1), w_gate_kv (d+1), w_so3 (so3_dim*d_so3),
    # w_sfast_proj (d*d_so3), gate_sfast (1), head (d_so3*num_classes)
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
    if arm in ("A5_Orda_NullAcute", "A5_Orda_PostCayley"):
        total += d_model  # null_key [1, H, 1, d_head]
    if arm == "A5_Orda_PostCayley":
        total += (d_model + 1) + (n_q * 9 * 4) + 1  # w_carry + w_post_spinor + post_gate
    return int(total)


def compute_v4_budget_report(d_model: int = 128, n_heads: int = 4) -> Dict[str, Any]:
    """Pure-stdlib exact CS-08 <= 0.5% parity certificate across all 4 tasks & 3 arms."""
    tasks: Dict[str, Any] = {}
    all_pass = True
    for tname, vocab_size, num_classes in H16E_V4_TASK_SPECS:
        ref_p = analytical_non_embedding_params("A5_Baseline", d_model, n_heads, num_classes)
        arms_info: Dict[str, Any] = {}
        max_delta = 0.0
        for arm in H16E_V4_ARMS:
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
        "schema": "s116_h16e_v4_orda_macro2_budget_v1",
        "d_model": d_model,
        "n_heads": n_heads,
        "tan_pi_10": round(TAN_PI_10, 10),
        "tan_pi_5": round(TAN_PI_5, 10),
        "acute_bias_scale": round(ACUTE_BIAS_SCALE, 10),
        "theoretical_max_init_w_norm": round(TAN_PI_10 + ACUTE_BIAS_SCALE, 10),
        "all_cs08_pass": all_pass,
        "tasks": tasks,
    }
    canon = json.dumps(report, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
    report["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    return report


# ---------------------------------------------------------------------------
# 2. PyTorch Acute Cayley Head & Orda-Fix Unified A5 Models
# ---------------------------------------------------------------------------

if HAS_TORCH:

    class AcuteBoundedCayleySU2Head(nn.Module):
        """EXP-Q27b Acute C_10^+ Basin BoundedCayleySU2Head.

        Initializes `W_cayley` with exact top singular value `sigma_max(W) == tan(pi/10) = 0.32492`
        and golden-spiral per-spinor bias `||b_f|| = 0.5 * tan(pi/10) = 0.16246`. For any unit-norm
        input `||x||_2 = 1`, every spinor satisfies:
            ||w_f|| <= ||raw_w_f|| <= sigma_max(W) + ||b_f|| = 1.5 * tan(pi/10) = 0.4874 < tan(pi/5) = 0.72654,
        guaranteeing 100% acute-hemisphere initialization (`|q_0| > cos(pi/5) = phi/2`) across all seeds!
        """

        def __init__(self, d_in: int, n_spinors: int, r_max: float = 1.5) -> None:
            super().__init__()
            self.n_spinors = n_spinors
            self.inv_rmax2 = 1.0 / (r_max * r_max)
            self.proj_w = nn.Linear(d_in, n_spinors * 3, bias=True)
            with torch.no_grad():
                nn.init.orthogonal_(self.proj_w.weight, gain=1.0)
                s_vals = torch.linalg.svdvals(self.proj_w.weight)
                s_max = float(s_vals[0].item())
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

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            w = self.compute_bounded_w(x)
            w2 = (w * w).sum(dim=-1, keepdim=True)
            inv = 1.0 / (1.0 + w2)
            return torch.cat([(1.0 - w2) * inv, (2.0 * inv) * w], dim=-1)


    class H16eV4OrdaA5Model(nn.Module):
        """CS-08 <= 0.5% parameter-matched `A5_Orda_NullAcute` & `A5_Orda_PostCayley`."""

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
            _require_ok(arm in ("A5_Orda_NullAcute", "A5_Orda_PostCayley"), f"Invalid Orda arm: {arm!r}")
            _require_ok(d_model % (4 * n_heads) == 0, "d_model must be multiple of 4*n_heads")
            self.arm = arm
            self.use_post_cayley = (arm == "A5_Orda_PostCayley")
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
            self.cayley_head = AcuteBoundedCayleySU2Head(d_model, self.n_q, r_max=1.5)
            self.decay_logit = nn.Parameter(torch.zeros(n_heads, 1))
            self.logit_scale = nn.Parameter(torch.tensor(math.sqrt(float(d_model))))

            # EXP-Q27a: Learned null key slot k_0 (paired with fixed v_0 = 0) + additive gate!
            self.null_key = nn.Parameter(torch.randn(1, n_heads, 1, self.d_head) * 0.1)
            self.w_gate_kv = nn.Linear(d_model, 1, bias=True)
            nn.init.zeros_(self.w_gate_kv.weight)
            nn.init.constant_(self.w_gate_kv.bias, -1.0)

            # EXP-Q27c: Strictly causal post-Cayley V_ring write (learned carry gate + per-spinor SO(3)->4D tap)
            if self.use_post_cayley:
                self.w_carry = nn.Linear(d_model, 1, bias=True)
                nn.init.zeros_(self.w_carry.weight)
                nn.init.zeros_(self.w_carry.bias)
                self.w_post_spinor = nn.Parameter(torch.empty(self.n_q, 9, 4))
                nn.init.normal_(self.w_post_spinor, mean=0.0, std=1.0 / math.sqrt(9.0))
                self.post_gate = nn.Parameter(torch.tensor(0.0))

            so3_dim = self.n_q * 9
            d_so3 = _analytical_d_so3(arm, d_model, num_classes)
            self.w_so3 = nn.Linear(so3_dim, d_so3, bias=False)
            self.w_sfast_proj = nn.Linear(d_model, d_so3, bias=False)
            self.gate_sfast = nn.Parameter(torch.tensor(-2.0))
            self.head = nn.Linear(d_so3, num_classes, bias=False)

        def non_embedding_param_count(self) -> int:
            return sum(p.numel() for name, p in self.named_parameters() if not name.startswith("embed."))

        def compute_v_ring_flat(self, x: torch.Tensor) -> torch.Tensor:
            """Compute causal V_ring values `[B, T, d_model]` (strictly depends only on positions <= t)."""
            bsz, seq_len, _ = x.shape
            v_flat = F.normalize(self.w_v(x), p=2, dim=-1, eps=1e-6)
            if not self.use_post_cayley:
                return v_flat

            # Strictly causal Stage-1 Cayley evaluation & 2-step resettable composition:
            #   q_post[t] = q_prev_gated[t] * dq_1[t], where q_prev_gated[t] uses ONLY t-1 (identity at t=0).
            dq_1 = self.cayley_head(v_flat)  # [B, T, n_q, 4]
            q_ident = torch.zeros(bsz, 1, self.n_q, 4, device=x.device, dtype=x.dtype)
            q_ident[..., 0] = 1.0
            dq_prev = torch.cat([q_ident, dq_1[:, :-1]], dim=1) if seq_len > 1 else q_ident[:, :seq_len]
            dq_prev_pos = torch.where(dq_prev[..., :1] < 0.0, -dq_prev, dq_prev)
            carry = torch.sigmoid(self.w_carry(x)).view(bsz, seq_len, 1, 1)
            q_prev_gated = F.normalize(
                torch.cat([(1.0 - carry) + carry * dq_prev_pos[..., :1], carry * dq_prev_pos[..., 1:]], dim=-1),
                p=2,
                dim=-1,
                eps=1e-6,
            )
            q_post = F.normalize(_torch_q_mul(q_prev_gated, dq_1), p=2, dim=-1, eps=1e-6)
            so3_post = torch_su2_to_so3_9d(q_post)  # [B, T, n_q, 9], ±I-invariant!
            post_vec = torch.einsum("btfi,fio->btfo", so3_post, self.w_post_spinor).reshape(bsz, seq_len, self.d_model)
            g_post = torch.sigmoid(self.post_gate)
            return F.normalize(v_flat + g_post * post_vec, p=2, dim=-1, eps=1e-6)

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

            # Standard causal token-to-token KQ scores (also reused by S_fast residual)
            raw_kq = torch.einsum("bqhd,bkhd->bhqk", q, k) / math.sqrt(float(self.d_head))
            tok_scores = raw_kq.masked_fill(~causal_ok.view(1, 1, seq_len, seq_len), float("-inf"))

            # EXP-Q27a: Prepend learned null key k_0 paired with exact zero value v_0 = 0 (always unmasked!)
            k0 = F.normalize(self.null_key, p=2, dim=-1, eps=1e-6)  # [1, H, 1, d_head]
            null_score = torch.einsum("bqhd,ahkd->bhqk", q, k0) / math.sqrt(float(self.d_head))  # [B, H, T, 1]
            scores_aug = torch.cat([null_score, tok_scores], dim=-1)  # [B, H, T, T+1]
            v_ring_tok = v.permute(0, 2, 1, 3)  # [B, H, T, d_head]
            v_zero = torch.zeros(bsz, self.n_heads, 1, self.d_head, device=x.device, dtype=x.dtype)
            v_ring_aug = torch.cat([v_zero, v_ring_tok], dim=2)  # [B, H, T+1, d_head]

            ret, _ = HardFMNMXAttentionSTE.apply(scores_aug, v_ring_aug, cur_beta, 0.25)
            y_mem = ret.permute(0, 2, 1, 3).reshape(bsz, seq_len, self.d_model)

            # EXP-Q27a additive null-slot gating: preserves exact unit tangent gain on x when y_mem == 0!
            g_kv = torch.sigmoid(self.w_gate_kv(x))
            h_gen = F.normalize(x + g_kv * self.w_mem_out(y_mem), p=2, dim=-1, eps=1e-6)

            # Stage 2: Ordered Multiplicative AcuteBoundedCayleySU2 Holonomy Scan -> ±I-invariant SO(3) + S_fast
            du = self.cayley_head(h_gen)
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


    def build_v4_model(
        arm: str,
        vocab_size: int,
        num_classes: int,
        d_model: int = 128,
        n_heads: int = 4,
        beta: float = 8.0,
    ) -> nn.Module:
        _require_ok(arm in H16E_V4_ARMS, f"Unknown H16e-v4 arm: {arm!r}")
        if arm == "A5_Baseline":
            return H16eGroupModel(
                arm="A5_CellOp_Unified_A3plusA4",
                vocab_size=vocab_size,
                num_classes=num_classes,
                d_model=d_model,
                n_heads=n_heads,
                beta=beta,
            )
        return H16eV4OrdaA5Model(
            arm=arm,
            vocab_size=vocab_size,
            num_classes=num_classes,
            d_model=d_model,
            n_heads=n_heads,
            beta=beta,
        )


    def verify_v4_cpu_invariants(d_model: int = 128, n_heads: int = 4) -> Dict[str, Any]:
        """CPU-only verification of all 4 #3423 preflight gates (0 GPU touch)."""
        dev = torch.device("cpu")

        # (i) Exact 0.0 causality leak on post-Cayley V_ring AND full logits
        torch.manual_seed(42)
        m_post = build_v4_model("A5_Orda_PostCayley", 93, 60, d_model=d_model, n_heads=n_heads).to(dev)
        m_post.eval()
        gen_c = torch.Generator(device=dev)
        gen_c.manual_seed(12345)
        toks_a = torch.randint(0, 93, (4, 24), generator=gen_c, device=dev)
        toks_b = toks_a.clone()
        cut = 11
        toks_b[:, cut + 1 :] = (toks_b[:, cut + 1 :] + 17) % 93
        with torch.no_grad():
            xa = F.normalize(m_post.embed(toks_a), p=2, dim=-1, eps=1e-6)
            xb = F.normalize(m_post.embed(toks_b), p=2, dim=-1, eps=1e-6)
            va = m_post.compute_v_ring_flat(xa)
            vb = m_post.compute_v_ring_flat(xb)
            vring_leak = float((va[:, : cut + 1] - vb[:, : cut + 1]).abs().max().item())
            la = m_post(toks_a, return_seq=True)
            lb = m_post(toks_b, return_seq=True)
            logit_leak = float((la[:, : cut + 1] - lb[:, : cut + 1]).abs().max().item())
        _require_ok(vring_leak == 0.0, f"Post-Cayley V_ring causality leak: {vring_leak}")
        _require_ok(logit_leak == 0.0, f"Post-Cayley logit causality leak: {logit_leak}")

        # (ii) Exact live PyTorch nn.Module CS-08 <= 0.5% parity == analytical counts
        cs08_live: Dict[str, Any] = {}
        for tname, vocab_size, num_classes in H16E_V4_TASK_SPECS:
            cnts: Dict[str, int] = {}
            for arm in H16E_V4_ARMS:
                torch.manual_seed(42)
                mod = build_v4_model(arm, vocab_size, num_classes, d_model=d_model, n_heads=n_heads)
                actual = mod.non_embedding_param_count()
                expected = analytical_non_embedding_params(arm, d_model, n_heads, num_classes)
                _require_ok(actual == expected, f"Analytical mismatch {tname}/{arm}: {actual} != {expected}")
                cnts[arm] = actual
            ref_p = cnts["A5_Baseline"]
            md = max(abs(v - ref_p) * 100.0 / float(ref_p) for v in cnts.values())
            _require_ok(md <= 0.5, f"CS-08 violation on {tname}: {md:.4f}%")
            cs08_live[tname] = {"counts": cnts, "max_delta_pct": round(md, 4)}

        # (iii) 100% initial ||w|| < tan(pi/5) across 100% of tokens & 5 seeds + exact sigma_max == tan(pi/10)
        max_w_norm = 0.0
        max_sigma_err = 0.0
        acute_total = 0
        acute_under_tan_pi5 = 0
        for arm in ("A5_Orda_NullAcute", "A5_Orda_PostCayley"):
            for seed in (7, 42, 137, 2026, 9999):
                torch.manual_seed(seed)
                mod = build_v4_model(arm, 93, 60, d_model=d_model, n_heads=n_heads)
                s_max = float(torch.linalg.svdvals(mod.cayley_head.proj_w.weight)[0].item())
                max_sigma_err = max(max_sigma_err, abs(s_max - TAN_PI_10))
                all_toks = torch.arange(93, dtype=torch.long).unsqueeze(0)
                with torch.no_grad():
                    x_emb = F.normalize(mod.embed(all_toks), p=2, dim=-1, eps=1e-6)
                    w_vec = mod.cayley_head.compute_bounded_w(x_emb)  # [1, 93, n_q, 3]
                    w_norms = w_vec.norm(dim=-1)
                    max_w_norm = max(max_w_norm, float(w_norms.max().item()))
                    acute_total += int(w_norms.numel())
                    acute_under_tan_pi5 += int((w_norms < TAN_PI_5).sum().item())
        _require_ok(max_sigma_err <= 1e-5, f"sigma_max(W_cayley) drift: {max_sigma_err}")
        _require_ok(acute_under_tan_pi5 == acute_total and max_w_norm < TAN_PI_5, "Acute init boundary breached")

        # (iv) 2-step CPU AdamW smoke & finite gradients on BOTH H16e_M_A5 and H16e_M2_A5 across all 3 arms
        gens, table, order = build_group_generators("A5")
        gens_t = torch.tensor(gens, dtype=torch.long, device=dev)
        table_t = torch.tensor(table, dtype=torch.long, device=dev)
        smoke: Dict[str, Any] = {}
        for tkind, tname, t_len in (("macro1", "H16e_M_A5", 24), ("macro2", "H16e_M2_A5", 32)):
            prefix_len = 16 if tkind == "macro2" else 8
            vocab_size = (2 * 8 * len(gens) + 8 + len(gens)) if tkind == "macro2" else (8 * len(gens) + 8 + len(gens))
            arm_smoke: Dict[str, Any] = {}
            for arm in H16E_V4_ARMS:
                torch.manual_seed(42)
                gen_s = torch.Generator(device=dev)
                gen_s.manual_seed(4201 + prefix_len)
                mod = build_v4_model(arm, vocab_size, order, d_model=d_model, n_heads=n_heads).to(dev)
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
                            f"Missing or non-finite grad on {tname}/{arm}/{pname}",
                        )
                    torch.nn.utils.clip_grad_norm_(mod.parameters(), 1.0)
                    opt.step()
                    losses.append(round(float(loss.item()), 6))
                arm_smoke[arm] = {"losses_2step": losses, "all_grads_finite": True}
            smoke[tname] = arm_smoke

        res: Dict[str, Any] = {
            "schema": "s116_h16e_v4_cpu_smoke_v1",
            "vring_causality_leak": vring_leak,
            "logit_causality_leak": logit_leak,
            "cs08_live": cs08_live,
            "acute_init": {
                "max_sigma_err_vs_tan_pi_10": round(max_sigma_err, 9),
                "max_init_w_norm": round(max_w_norm, 6),
                "tan_pi_5_limit": round(TAN_PI_5, 6),
                "tokens_spinors_checked": acute_total,
                "fraction_strictly_acute": round(float(acute_under_tan_pi5) / float(acute_total), 6),
            },
            "smoke_2step_cpu": smoke,
        }
        canon = json.dumps(res, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
        res["payload_sha256"] = hashlib.sha256(canon).hexdigest()
        return res


    def _train_eval_v4_task(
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

        model = build_v4_model(arm, vocab_size, order, d_model=d_model, n_heads=n_heads, beta=8.0).to(device)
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


    def run_h16e_v4_gpu_suite(
        out_json_path: str,
        seeds: Sequence[int] = (42, 137, 2026),
        steps_ms3: int = 1200,
        steps_ma5: int = 1600,
        steps_m2a5: int = 1600,
        include_wa5: bool = False,
        d_model: int = 128,
        n_heads: int = 4,
    ) -> Dict[str, Any]:
        _require_ok(HAS_TORCH, "PyTorch required for --run-h16e-v4-gpu")
        device = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
        tasks_spec: List[Tuple[str, str, str, int, int, int, Tuple[int, ...]]] = [
            ("H16e_M_S3", "macro1", "S3", steps_ms3, 256, 32, (64, 128, 256)),
            ("H16e_M_A5", "macro1", "A5", steps_ma5, 256, 32, (64, 128, 256)),
            ("H16e_M2_A5", "macro2", "A5", steps_m2a5, 256, 40, (64, 128, 256)),
        ]
        if include_wa5:
            tasks_spec.append(("H16e_W_A5", "word", "A5", steps_ma5, 256, 32, (64, 128, 256)))

        results: Dict[str, Any] = {
            "schema": "s116_h16e_v4_orda_macro2_gpu_results_v1",
            "device": torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu",
            "seeds": list(seeds),
            "d_model": d_model,
            "n_heads": n_heads,
            "arms": list(H16E_V4_ARMS),
            "tasks": {},
        }
        for task_key, tkind, gname, stp, bsz, t_tr, ev_lens in tasks_spec:
            arm_runs: Dict[str, Any] = {}
            for arm in H16E_V4_ARMS:
                seed_rows = [
                    _train_eval_v4_task(tkind, gname, arm, s, stp, bsz, t_tr, ev_lens, d_model, n_heads, device)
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
                    f"[H16e-v4] {task_key} {arm}: T128={mean_128:.2f}% (wall={mean_wall:.1f}s) by_len={mean_by_len}\n"
                )
                sys.stderr.flush()

            b_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_Baseline"]["per_seed"]]
            na_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_Orda_NullAcute"]["per_seed"]]
            pc_v = [r["ood_final_acc_pct"]["T128"] for r in arm_runs["A5_Orda_PostCayley"]["per_seed"]]
            pairs = [("NullAcute_vs_Base", na_v, b_v), ("PostCayley_vs_Base", pc_v, b_v), ("PostCayley_vs_NullAcute", pc_v, na_v)]
            tests = {name: paired_student_t_test(x, y) for name, x, y in pairs}
            p_adj = holm_bonferroni([tests[name]["p_raw"] for name, _, _ in pairs])
            for (name, _, _), pa in zip(pairs, p_adj):
                tests[name]["p_holm"] = round(pa, 8)
                tests[name]["p_raw"] = round(tests[name]["p_raw"], 8)
                tests[name]["mean_diff"] = round(tests[name]["mean_diff"], 4)
                tests[name]["t_stat"] = round(tests[name]["t_stat"], 4)

            p_ref = arm_runs["A5_Baseline"]["non_embedding_params"]
            max_d = max(abs(arm_runs[a]["non_embedding_params"] - p_ref) * 100.0 / float(p_ref) for a in H16E_V4_ARMS)
            results["tasks"][task_key] = {
                "arms": arm_runs,
                "stats_t128": tests,
                "cs08_max_non_embed_param_delta_pct": round(max_d, 4),
            }

        # Evaluate locked PREREG-S116-AMENDMENT5 gates literally
        ms3 = results["tasks"]["H16e_M_S3"]["arms"]
        ma5 = results["tasks"]["H16e_M_A5"]["arms"]
        m2 = results["tasks"]["H16e_M2_A5"]
        na_ma5_seeds = [r["ood_final_acc_pct"]["T128"] for r in ma5["A5_Orda_NullAcute"]["per_seed"]]
        na_ma5_t128 = ma5["A5_Orda_NullAcute"]["mean_ood_final_acc_pct"]["T128"]
        na_ma5_t256 = ma5["A5_Orda_NullAcute"]["mean_ood_final_acc_pct"]["T256"]
        b_ma5_t128 = ma5["A5_Baseline"]["mean_ood_final_acc_pct"]["T128"]
        b_ma5_t256 = ma5["A5_Baseline"]["mean_ood_final_acc_pct"]["T256"]
        na_ms3_t128 = ms3["A5_Orda_NullAcute"]["mean_ood_final_acc_pct"]["T128"]
        wa5_beats = False
        if "H16e_W_A5" in results["tasks"]:
            wa5 = results["tasks"]["H16e_W_A5"]["arms"]
            wa5_beats = wa5["A5_Orda_NullAcute"]["mean_ood_final_acc_pct"]["T256"] > wa5["A5_Baseline"]["mean_ood_final_acc_pct"]["T256"]

        g1_all3 = all(v >= 20.0 for v in na_ma5_seeds)
        g1_beats_both = (na_ma5_t128 > b_ma5_t128) and (na_ma5_t256 > b_ma5_t256)
        g1_ms3_ok = na_ms3_t128 >= 90.0
        if g1_all3 and g1_beats_both and g1_ms3_ok:
            g1_verdict = "CONFIRMED"
        elif (na_ma5_t128 > b_ma5_t128) or (na_ma5_t256 > b_ma5_t256) or wa5_beats:
            g1_verdict = "PARTIAL"
        else:
            g1_verdict = "FALSIFIED"

        pc_m2_t64 = m2["arms"]["A5_Orda_PostCayley"]["mean_ood_final_acc_pct"]["T64"]
        pc_m2_t128 = m2["arms"]["A5_Orda_PostCayley"]["mean_ood_final_acc_pct"]["T128"]
        b_m2_t128 = m2["arms"]["A5_Baseline"]["mean_ood_final_acc_pct"]["T128"]
        p_m2 = m2["stats_t128"]["PostCayley_vs_Base"]["p_holm"]
        if pc_m2_t64 >= 50.0 and pc_m2_t128 >= 50.0 and b_m2_t128 <= 5.0 and p_m2 < 0.05:
            g2_verdict = "CONFIRMED"
        elif (pc_m2_t64 >= 15.0 or pc_m2_t128 >= 15.0) and b_m2_t128 <= 5.0:
            g2_verdict = "PARTIAL"
        else:
            g2_verdict = "FALSIFIED"

        results["prereg_s116_amendment5_gate"] = {
            "g1_null_acute_verdict": g1_verdict,
            "g1_all3_seeds_ge20": g1_all3,
            "g1_beats_baseline_t128_and_t256": g1_beats_both,
            "g1_ms3_ge90": g1_ms3_ok,
            "g1_wa5_t256_beats_baseline": wa5_beats,
            "g2_post_cayley_m2_verdict": g2_verdict,
            "g2_pc_m2_t64": pc_m2_t64,
            "g2_pc_m2_t128": pc_m2_t128,
            "g2_base_m2_t128": b_m2_t128,
            "g2_p_holm": p_m2,
        }

        canon = json.dumps(results, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("utf-8")
        results["payload_sha256"] = hashlib.sha256(canon).hexdigest()
        Path(out_json_path).write_text(json.dumps(results, sort_keys=True, indent=2, allow_nan=False) + "\n", encoding="utf-8")
        return results


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S116 H16e-v4 Orda A5 Macro-Composition Suite")
    parser.add_argument("--budget-json", action="store_true")
    parser.add_argument("--cpu-smoke", action="store_true")
    parser.add_argument("--run-h16e-v4-gpu", action="store_true")
    parser.add_argument("--include-wa5", action="store_true")
    parser.add_argument("--out-json", default="")
    parser.add_argument("--seeds", default="42,137,2026")
    parser.add_argument("--steps-ms3", type=int, default=1200)
    parser.add_argument("--steps-ma5", type=int, default=1600)
    parser.add_argument("--steps-m2a5", type=int, default=1600)
    args = parser.parse_args(argv)
    if args.budget_json:
        rep = compute_v4_budget_report()
        sys.stdout.write(json.dumps(rep, sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0
    if args.cpu_smoke:
        _require_ok(HAS_TORCH, "PyTorch required for --cpu-smoke")
        res = verify_v4_cpu_invariants()
        sys.stdout.write(json.dumps(res, sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0
    if args.run_h16e_v4_gpu:
        _require_ok(HAS_TORCH, "PyTorch required for --run-h16e-v4-gpu")
        _require_ok(bool(args.out_json), "--out-json required")
        seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
        res = run_h16e_v4_gpu_suite(
            out_json_path=args.out_json,
            seeds=seeds,
            steps_ms3=args.steps_ms3,
            steps_ma5=args.steps_ma5,
            steps_m2a5=args.steps_m2a5,
            include_wa5=args.include_wa5,
        )
        sys.stdout.write(f"S116_H16E_V4_GPU_DONE sha256={res['payload_sha256']}\n")
        return 0
    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
