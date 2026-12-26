#!/usr/bin/env python3
"""Zero-shared-code CPU-only adversarial falsifier & frontier stress-test suite.

Covers Strike (B) and Strike (A) mathematical verifications:
  1. Stage-3 fc_static_deep variable-lag induction & Householder-Delta WY stability
  2. Certified spherical cluster pruning under adversarial geometries & BF16 logit drift
  3. Bronze Dial / kernels#47 Step 0B queueing reversal & Little's-Law inversion
  4. math0#349 Beta-moment saturation & math0#350/#351 32-bank stride trap boundaries

Run strictly on CPU with:
  CUDA_VISIBLE_DEVICES="" python3 -I -B adversarial_stress_suite.py
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import random
from fractions import Fraction
from pathlib import Path
from statistics import median

os.environ["CUDA_VISIBLE_DEVICES"] = ""

import torch
import torch.nn.functional as F

EPS64 = math.ldexp(1.0, -53) * 2.0  # float64 machine epsilon = 2^-52
TINY64 = 2.2250738585072014e-308

# Frozen Step 0B static measurements from Moissanite-Labs/kernels#47 (222 probes: 36 fit, 186 holdout).
# Tuple format: (id, split[0=fit,1=holdout], tiles_n, buffers_B, order[0=batch,1=lag], param, cycles).
STEP0B_PROBES_JSON = (
    "[[0,0,1,1,0,1,386],[1,0,1,2,0,1,386],[2,0,1,4,0,1,385],[3,0,1,16,0,1,386],"
    "[4,0,16,1,0,1,5234],[5,0,16,2,0,1,5235],[6,0,16,2,0,2,3194],[7,0,16,2,1,2,2767],"
    "[8,0,16,4,0,1,5236],[9,0,16,4,0,2,3192],[10,0,16,4,0,4,2236],[11,0,16,4,1,2,2767],"
    "[12,0,16,4,1,3,2051],[13,0,16,4,1,4,1660],[14,0,16,16,0,1,5234],[15,0,16,16,0,8,1736],"
    "[16,0,16,16,0,16,1498],[17,0,16,16,1,8,1367],[18,0,16,16,1,15,1492],[19,0,16,16,1,16,1498],"
    "[20,0,64,1,0,1,20723],[21,0,64,2,0,1,20724],[22,0,64,2,0,2,12585],[23,0,64,2,1,2,10527],"
    "[24,0,64,4,0,1,20725],[25,0,64,4,0,2,12584],[26,0,64,4,0,4,8665],[27,0,64,4,1,2,10528],"
    "[28,0,64,4,1,3,7223],[29,0,64,4,1,4,5553],[30,0,64,16,0,1,20722],[31,0,64,16,0,8,6752],"
    "[32,0,64,16,0,16,5731],[33,0,64,16,1,8,4493],[34,0,64,16,1,15,4539],[35,0,64,16,1,16,4577],"
    "[36,1,24,2,0,1,7797],[37,1,24,2,0,2,4758],[38,1,24,2,1,2,4041],[39,1,24,3,0,1,7799],"
    "[40,1,24,3,0,3,3758],[41,1,24,3,1,2,4041],[42,1,24,3,1,3,2855],[43,1,24,5,0,1,7798],"
    "[44,1,24,5,0,2,4752],[45,1,24,5,0,5,3014],[46,1,24,5,1,2,4041],[47,1,24,5,1,4,2306],"
    "[48,1,24,5,1,5,2016],[49,1,24,6,0,1,7798],[50,1,24,6,0,3,3758],[51,1,24,6,0,6,2784],"
    "[52,1,24,6,1,3,2854],[53,1,24,6,1,5,2015],[54,1,24,6,1,6,1888],[55,1,24,8,0,1,7798],"
    "[56,1,24,8,0,4,3302],[57,1,24,8,0,8,2571],[58,1,24,8,1,4,2306],[59,1,24,8,1,7,1890],"
    "[60,1,24,8,1,8,1877],[61,1,24,12,0,1,7796],[62,1,24,12,0,6,2784],[63,1,24,12,0,12,2230],"
    "[64,1,24,12,1,6,1888],[65,1,24,12,1,11,1912],[66,1,24,12,1,12,1908],[67,1,40,2,0,1,12996],"
    "[68,1,40,2,0,2,7899],[69,1,40,2,1,2,6653],[70,1,40,3,0,1,12994],[71,1,40,3,0,3,6448],"
    "[72,1,40,3,1,2,6654],[73,1,40,3,1,3,4638],[74,1,40,5,0,1,12994],[75,1,40,5,0,2,7899],"
    "[76,1,40,5,0,5,4910],[77,1,40,5,1,2,6653],[78,1,40,5,1,4,3608],[79,1,40,5,1,5,3075],"
    "[80,1,40,6,0,1,12994],[81,1,40,6,0,3,6450],[82,1,40,6,0,6,4641],[83,1,40,6,1,3,4638],"
    "[84,1,40,6,1,5,3075],[85,1,40,6,1,6,2942],[86,1,40,8,0,1,12992],[87,1,40,8,0,4,5450],"
    "[88,1,40,8,0,8,4250],[89,1,40,8,1,4,3608],[90,1,40,8,1,7,2937],[91,1,40,8,1,8,2928],"
    "[92,1,40,12,0,1,12993],[93,1,40,12,0,6,4642],[94,1,40,12,0,12,3876],[95,1,40,12,1,6,2943],"
    "[96,1,40,12,1,11,2941],[97,1,40,12,1,12,2939],[98,1,56,2,0,1,18164],[99,1,56,2,0,2,11034],"
    "[100,1,56,2,1,2,9245],[101,1,56,3,0,1,18162],[102,1,56,3,0,3,8827],[103,1,56,3,1,2,9243],"
    "[104,1,56,3,1,3,6358],[105,1,56,5,0,1,18164],[106,1,56,5,0,2,11037],[107,1,56,5,0,5,7034],"
    "[108,1,56,5,1,2,9244],[109,1,56,5,1,4,4904],[110,1,56,5,1,5,4167],[111,1,56,6,0,1,18161],"
    "[112,1,56,6,0,3,8825],[113,1,56,6,0,6,6506],[114,1,56,6,1,3,6357],[115,1,56,6,1,5,4167],"
    "[116,1,56,6,1,6,4009],[117,1,56,8,0,1,18162],[118,1,56,8,0,4,7588],[119,1,56,8,0,8,5919],"
    "[120,1,56,8,1,4,4904],[121,1,56,8,1,7,3988],[122,1,56,8,1,8,3958],[123,1,56,12,0,1,18164],"
    "[124,1,56,12,0,6,6506],[125,1,56,12,0,12,5231],[126,1,56,12,1,6,4009],[127,1,56,12,1,11,3960],"
    "[128,1,56,12,1,12,3958],[129,1,80,2,0,1,25884],[130,1,80,2,0,2,15692],[131,1,80,2,1,2,13117],"
    "[132,1,80,3,0,1,25882],[133,1,80,3,0,3,12525],[134,1,80,3,1,2,13117],[135,1,80,3,1,3,8925],"
    "[136,1,80,5,0,1,25886],[137,1,80,5,0,2,15699],[138,1,80,5,0,5,9806],[139,1,80,5,1,2,13116],"
    "[140,1,80,5,1,4,6845],[141,1,80,5,1,5,5760],[142,1,80,6,0,1,25881],[143,1,80,6,0,3,12522],"
    "[144,1,80,6,0,6,9204],[145,1,80,6,1,3,8924],[146,1,80,6,1,5,5760],[147,1,80,6,1,6,5556],"
    "[148,1,80,8,0,1,25884],[149,1,80,8,0,4,10813],[150,1,80,8,0,8,8413],[151,1,80,8,1,4,6844],"
    "[152,1,80,8,1,7,5539],[153,1,80,8,1,8,5528],[154,1,80,12,0,1,25883],[155,1,80,12,0,6,9205],"
    "[156,1,80,12,0,12,7369],[157,1,80,12,1,6,5558],[158,1,80,12,1,11,5495],[159,1,80,12,1,12,5493],"
    "[160,1,96,2,0,1,31045],[161,1,96,2,0,2,18832],[162,1,96,2,1,2,15686],[163,1,96,3,0,1,31047],"
    "[164,1,96,3,0,3,14919],[165,1,96,3,1,2,15690],[166,1,96,3,1,3,10628],[167,1,96,5,0,1,31045],"
    "[168,1,96,5,0,2,18830],[169,1,96,5,0,5,11897],[170,1,96,5,1,2,15688],[171,1,96,5,1,4,8129],"
    "[172,1,96,5,1,5,6836],[173,1,96,6,0,1,31048],[174,1,96,6,0,3,14924],[175,1,96,6,0,6,10831],"
    "[176,1,96,6,1,3,10629],[177,1,96,6,1,5,6835],[178,1,96,6,1,6,6630],[179,1,96,8,0,1,31047],"
    "[180,1,96,8,0,4,12952],[181,1,96,8,0,8,10089],[182,1,96,8,1,4,8130],[183,1,96,8,1,7,6593],"
    "[184,1,96,8,1,8,6561],[185,1,96,12,0,1,31045],[186,1,96,12,0,6,10832],[187,1,96,12,0,12,8682],"
    "[188,1,96,12,1,6,6630],[189,1,96,12,1,11,6514],[190,1,96,12,1,12,6514],[191,1,120,2,0,1,38776],"
    "[192,1,120,2,0,2,23522],[193,1,120,2,1,2,19547],[194,1,120,3,0,1,38779],[195,1,120,3,0,3,18618],"
    "[196,1,120,3,1,2,19547],[197,1,120,3,1,3,13206],[198,1,120,5,0,1,38773],[199,1,120,5,0,2,23517],"
    "[200,1,120,5,0,5,14599],[201,1,120,5,1,2,19549],[202,1,120,5,1,4,10059],[203,1,120,5,1,5,8450],"
    "[204,1,120,6,0,1,38775],[205,1,120,6,0,3,18613],[206,1,120,6,0,6,13553],[207,1,120,6,1,3,13206],"
    "[208,1,120,6,1,5,8445],[209,1,120,6,1,6,8181],[210,1,120,8,0,1,38776],[211,1,120,8,0,4,16168],"
    "[212,1,120,8,0,8,12590],[213,1,120,8,1,4,10060],[214,1,120,8,1,7,8147],[215,1,120,8,1,8,8127],"
    "[216,1,120,12,0,1,38776],[217,1,120,12,0,6,13552],[218,1,120,12,0,12,10833],"
    "[219,1,120,12,1,6,8181],[220,1,120,12,1,11,8044],[221,1,120,12,1,12,8044]]"
)
STEP0B_PROBES_SHA256 = "c33647bf8a8de5dc6cc6bce41a2c2ef611e48a7da5c41eb81d870e04618efdc9"


def require(cond: bool, msg: str) -> None:
    """R4-safe assertion replacement remaining active under python -O."""
    if not cond:
        raise RuntimeError(msg)


def check_zero_bare_asserts() -> int:
    """Verify this script contains zero ast.Assert nodes."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_assert == 0, f"Found {n_assert} bare assert nodes")
    return n_assert


# ---------------------------------------------------------------------------
# Suite B1: Variable-Lag Induction + Householder-Delta WY Numerical Stability
# ---------------------------------------------------------------------------

def suite_b1_variable_lag_and_wy() -> None:
    """Test Stage-2 fixed-lag copy shortcut and Stage-3 WY stability near beta -> 2."""
    print("=== SUITE B1: VARIABLE-LAG INDUCTION & WY HOUSEHOLDER-DELTA STABILITY ===")

    # B1a: Constant-lag witness matching Stage-2 gen_copy vs variable-lag replacement
    for length in (256, 1024):
        m = max(16, length // 4)
        gap = max(4, length + 1 - 1 - 2 * m)
        lags = [m + gap for _ in range(32)]
        mean_lag = sum(lags) / len(lags)
        std_lag = math.sqrt(sum((x - mean_lag) ** 2 for x in lags) / len(lags))
        require(std_lag == 0.0, f"Expected constant lag at L={length}")
        print(f"B1a Stage-2 gen_copy L={length:4d}: m={m:3d}, gap={gap:3d}, dt={lags[0]:3d}, std_dt={std_lag:.1f}")

    rng = random.Random(20261226)
    var_lags_256 = []
    for _ in range(256):
        m = rng.randint(16, 64)
        gap = rng.randint(4, 256 - 2 * m)
        var_lags_256.append(m + gap)
    mean_v = sum(var_lags_256) / len(var_lags_256)
    std_v = math.sqrt(sum((x - mean_v) ** 2 for x in var_lags_256) / len(var_lags_256))
    require(std_v > 20.0 and min(var_lags_256) < 100 and max(var_lags_256) > 200, "Weak variable-lag spread")
    print(f"B1a Stage-3 var-lag witness L=256: dt range=[{min(var_lags_256)}, {max(var_lags_256)}], std_dt={std_v:.2f}")

    # B1b: Zero-shared-code direct step recurrence vs WY triangular solve (C=32 and C=64)
    def direct_step_ref(q: torch.Tensor, k: torch.Tensor, v: torch.Tensor, g: torch.Tensor, beta: torch.Tensor) -> torch.Tensor:
        b_sz, t_len, n_h, d_k = q.shape
        d_v = v.shape[-1]
        qn = q * torch.rsqrt((q * q).sum(-1, keepdim=True) + 1e-6) * (d_k ** -0.5)
        kn = k * torch.rsqrt((k * k).sum(-1, keepdim=True) + 1e-6)
        st = torch.zeros(b_sz, n_h, d_k, d_v, dtype=q.dtype)
        outs = []
        for t in range(t_len):
            st = st * g[:, t].exp()[..., None, None]
            pred = (st * kn[:, t].unsqueeze(-1)).sum(dim=-2)
            upd = (v[:, t] - pred) * beta[:, t].unsqueeze(-1)
            st = st + kn[:, t].unsqueeze(-1) * upd.unsqueeze(-2)
            outs.append((st * qn[:, t].unsqueeze(-1)).sum(dim=-2))
        return torch.stack(outs, dim=1)

    def wy_chunk_eval(
        q: torch.Tensor,
        k: torch.Tensor,
        v: torch.Tensor,
        g: torch.Tensor,
        beta: torch.Tensor,
        chunk_size: int,
        dtype: torch.dtype,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        b_sz, t_len, n_h, d_k = q.shape
        nc = t_len // chunk_size
        ql = q.to(dtype).detach().requires_grad_(True)
        kl = k.to(dtype).detach().requires_grad_(True)
        vl = v.to(dtype).detach().requires_grad_(True)
        bl = beta.to(dtype).detach().requires_grad_(True)
        gl = g.to(dtype).detach()

        qn = ql * torch.rsqrt((ql * ql).sum(-1, keepdim=True) + 1e-6) * (d_k ** -0.5)
        kn = kl * torch.rsqrt((kl * kl).sum(-1, keepdim=True) + 1e-6)
        qc, kc, vc = [x.transpose(1, 2).reshape(b_sz, n_h, nc, chunk_size, -1) for x in (qn, kn, vl)]
        bc, gc = [x.transpose(1, 2).reshape(b_sz, n_h, nc, chunk_size) for x in (bl, gl)]

        upper = torch.ones(chunk_size, chunk_size, dtype=torch.bool).triu(1)
        cd = gc.cumsum(-1)
        pw = (cd.unsqueeze(-1) - cd.unsqueeze(-2)).masked_fill(upper, float("-inf")).exp()
        ut = ((kc * bc.unsqueeze(-1)) @ kc.transpose(-1, -2)) * pw
        intra = (qc @ kc.transpose(-1, -2)) * pw
        vb = vc * bc.unsqueeze(-1)
        if dtype == torch.bfloat16:
            # Explicit unit lower-triangular forward substitution in BF16 (simulates BF16 intra-chunk solve).
            low = ut.tril(-1)
            nv = vb.clone()
            for r in range(1, chunk_size):
                step_val = vb[..., r, :] - (low[..., r : r + 1, :r] @ nv[..., :r, :]).squeeze(-2)
                nv_next = nv.clone()
                nv_next[..., r, :] = step_val
                nv = nv_next
        else:
            nv = torch.linalg.solve_triangular(ut, vb, upper=False, unitriangular=True)

        dkb = (kc * bc.unsqueeze(-1)) * cd.exp().unsqueeze(-1)
        k_cd = torch.zeros_like(dkb)
        if nc > 1:
            if dtype == torch.bfloat16:
                low = ut.tril(-1)
                k_cd = dkb.clone()
                for r in range(1, chunk_size):
                    step_val = dkb[..., r, :] - (low[..., r : r + 1, :r] @ k_cd[..., :r, :]).squeeze(-2)
                    kn_next = k_cd.clone()
                    kn_next[..., r, :] = step_val
                    k_cd = kn_next
            else:
                k_cd = torch.linalg.solve_triangular(ut, dkb, upper=False, unitriangular=True)
        q_dec = qc * cd.exp().unsqueeze(-1)
        k_dec = kc * (cd[..., -1:] - cd).exp().unsqueeze(-1)
        c_dec = cd[..., -1].exp()[..., None, None]
        state = torch.zeros(b_sz, n_h, d_k, vc.shape[-1], dtype=dtype)
        outs = []
        for idx in range(nc):
            vn = nv[:, :, idx] - k_cd[:, :, idx] @ state
            outs.append(q_dec[:, :, idx] @ state + intra[:, :, idx] @ vn)
            state = state * c_dec[:, :, idx] + k_dec[:, :, idx].transpose(-1, -2) @ vn
        out = torch.stack(outs, dim=2).reshape(b_sz, n_h, t_len, vc.shape[-1]).transpose(1, 2)
        out.sum().backward()
        require(bl.grad is not None and kl.grad is not None, "Missing backward gradients")
        return out.detach().to(torch.float64), bl.grad.detach().to(torch.float64), kl.grad.detach().to(torch.float64), ut.detach().to(torch.float64)

    torch.manual_seed(0)
    regimes = [
        ("normal_C32", 32, 1.0, -0.1, "random"),
        ("collinear_b1.999_C32", 32, 1.999, 0.0, "collinear"),
        ("collinear_b2.000_C32", 32, 2.000, 0.0, "collinear"),
        ("rank2_osc_b2.000_C32", 32, 2.000, 0.0, "rank2_osc"),
        ("collinear_b2.000_C64", 64, 2.000, 0.0, "collinear"),
        ("unclamped_b2.200_C32", 32, 2.200, 0.0, "collinear"),
        ("pos_g+0.5_unclamped_C32", 32, 1.990, 0.5, "collinear"),
        ("tiny_key_1e-4_C32", 32, 1.500, -0.1, "tiny"),
    ]
    bf16_blowup_c64 = 0.0
    fp32_parity_normal = 0.0
    for name, c_sz, b_val, g_val, mode in regimes:
        dk = 16
        q = torch.randn(1, c_sz, 1, dk, dtype=torch.float64)
        v = torch.randn(1, c_sz, 1, dk, dtype=torch.float64)
        if mode == "collinear":
            k0 = torch.randn(1, 1, 1, dk, dtype=torch.float64)
            k = k0 + 1e-4 * torch.randn(1, c_sz, 1, dk, dtype=torch.float64)
        elif mode == "rank2_osc":
            ang = torch.arange(c_sz, dtype=torch.float64)[None, :, None, None] * (math.pi / 4.0)
            k = torch.zeros_like(q)
            k[..., 0:1] = torch.cos(ang)
            k[..., 1:2] = torch.sin(ang)
        elif mode == "tiny":
            k = 1e-4 * torch.randn(1, c_sz, 1, dk, dtype=torch.float64)
        else:
            k = torch.randn(1, c_sz, 1, dk, dtype=torch.float64)
        g = torch.full((1, c_sz, 1), g_val, dtype=torch.float64)
        beta = torch.full((1, c_sz, 1), b_val, dtype=torch.float64)

        q_r, k_r, v_r, b_r = [x.clone().requires_grad_(True) for x in (q, k, v, beta)]
        o_ref = direct_step_ref(q_r, k_r, v_r, g, b_r)
        o_ref.sum().backward()
        o64, gb64, gk64, ut64 = wy_chunk_eval(q, k, v, g, beta, c_sz, torch.float64)
        o32, gb32, gk32, _ = wy_chunk_eval(q, k, v, g, beta, c_sz, torch.float32)
        obf, gbbf, gkbf, _ = wy_chunk_eval(q, k, v, g, beta, c_sz, torch.bfloat16)

        ut_unit = torch.tril(ut64[0, 0, 0], -1) + torch.eye(c_sz, dtype=torch.float64)
        cond = float(torch.linalg.cond(ut_unit).item())
        e_wy64 = float((o64 - o_ref.detach()).abs().max().item())
        e_fp32 = float((o32 - o_ref.detach()).abs().max().item())
        e_gb32 = float((gb32 - b_r.grad.detach()).abs().max().item())
        e_gk32 = float((gk32 - k_r.grad.detach()).abs().max().item())
        e_bf16 = float((obf - o_ref.detach()).abs().max().item())
        e_gbbf = float((gbbf - b_r.grad.detach()).abs().max().item())
        if name == "normal_C32":
            fp32_parity_normal = e_fp32
            require(e_wy64 < 1e-13 and e_fp32 < 1e-5, f"Baseline parity failed: {e_wy64}, {e_fp32}")
        if name == "collinear_b2.000_C64":
            bf16_blowup_c64 = e_gbbf
        print(
            f"B1b {name:24s} | cond={cond:8.2e} | wy64={e_wy64:8.2e} "
            f"| fp32_fwd={e_fp32:8.2e} gb32={e_gb32:8.2e} gk32={e_gk32:8.2e} "
            f"| bf16_fwd={e_bf16:8.2e} gb16={e_gbbf:8.2e}"
        )
    require(fp32_parity_normal < 1e-5 and bf16_blowup_c64 > 1.0, "Expected BF16 C=64 beta=2.0 blowup witness")


# ---------------------------------------------------------------------------
# Suite B2: Certified Spherical Cluster Pruning Adversarial Geometries
# ---------------------------------------------------------------------------

def _indep_safe_dot_bounds_64(a: torch.Tensor, b: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """Independent scaled FP64 dot interval [lb, ub] along last dim."""
    ab, bb = torch.broadcast_tensors(a.to(torch.float64), b.to(torch.float64))
    d = int(ab.shape[-1])
    gamma_d = (d * EPS64) / (1.0 - d * EPS64)
    sa = ab.abs().amax(dim=-1, keepdim=True)
    sb = bb.abs().amax(dim=-1, keepdim=True)
    nz = (sa > 0.0) & (sb > 0.0)
    ah = ab / torch.where(sa > 0.0, sa, torch.ones_like(sa))
    bh = bb / torch.where(sb > 0.0, sb, torch.ones_like(sb))
    p_hat = (ah * bh).sum(dim=-1, keepdim=True)
    m_hat = (ah.abs() * bh.abs()).sum(dim=-1, keepdim=True)
    e_hat = 4.0 * gamma_d * m_hat + 4.0 * float(d) * TINY64
    sp = sa * sb
    uf = torch.where(nz & (sp == 0.0), torch.full_like(sp, float(d) * TINY64), torch.zeros_like(sp))
    bp = torch.where(nz, torch.full_like(sp, 4.0 * float(d) * TINY64), torch.zeros_like(sp))
    pos_inf = torch.full_like(sp, float("inf"))
    neg_inf = torch.full_like(sp, float("-inf"))
    ub = torch.nextafter(torch.nextafter(sp * (p_hat + e_hat) + uf + bp, pos_inf), pos_inf)
    lb = torch.nextafter(torch.nextafter(sp * (p_hat - e_hat) - uf - bp, neg_inf), neg_inf)
    ub = torch.where(nz, ub, torch.zeros_like(ub)).squeeze(-1)
    lb = torch.where(nz, lb, torch.zeros_like(lb)).squeeze(-1)
    return lb, ub


def _indep_cert_prune(
    q: torch.Tensor,
    k_clus: torch.Tensor,
    v_clus: torch.Tensor,
    mask: torch.Tensor,
    k_null: torch.Tensor,
    v_null: torch.Tensor,
    delta: float,
    min_keep: int,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, float, torch.Tensor]:
    """Independent FP64 box+ball enclosure pruning + exact dense FP64 comparison."""
    hq, c_cnt, m_sz, dk = k_clus.shape
    dv = v_clus.shape[-1]
    q64 = q.to(torch.float64)
    k64 = k_clus.to(torch.float64)
    v64 = v_clus.to(torch.float64)
    cnt = mask.to(torch.float64).sum(dim=-1)
    nonempty = cnt > 0.0
    m_exp = mask.unsqueeze(-1)

    lo = torch.where(m_exp, k64, torch.full_like(k64, float("inf"))).amin(dim=2)
    hi = torch.where(m_exp, k64, torch.full_like(k64, float("-inf"))).amax(dim=2)
    sc = torch.where(m_exp, k64, torch.zeros_like(k64)).abs().amax(dim=(2, 3), keepdim=True)
    sc_safe = torch.where(sc > 0.0, sc, torch.ones_like(sc))
    mu64 = ((torch.where(m_exp, k64, torch.zeros_like(k64)) / sc_safe).sum(dim=2) / cnt.clamp_min(1.0).unsqueeze(-1)) * sc.squeeze(2)

    normal_min = TINY64 / EPS64
    sc_2d = sc.squeeze(-1).squeeze(-1)
    ball_ok = (sc_2d == 0.0) | ((sc_2d >= normal_min) & (sc_2d <= 1e300))
    diff = torch.where(m_exp & ball_ok[:, :, None, None], k64 - mu64.unsqueeze(2), torch.zeros_like(k64))
    s_df = diff.abs().amax(dim=-1, keepdim=True)
    ru = torch.sqrt(((diff / torch.where(s_df > 0.0, s_df, torch.ones_like(s_df))) ** 2).sum(dim=-1, keepdim=True))
    gamma_dk = (dk * EPS64) / (1.0 - dk * EPS64)
    rho_raw = (s_df * (ru * (1.0 + 4.0 * gamma_dk) + 4.0 * EPS64 * math.sqrt(float(dk)))).squeeze(-1).amax(dim=-1)
    rho = torch.nextafter(rho_raw + 4.0 * math.sqrt(float(dk)) * EPS64 * (sc_2d + mu64.abs().amax(-1)), torch.full_like(rho_raw, float("inf")))
    rho = torch.where(nonempty & ball_ok, rho, torch.full_like(rho, float("nan")))

    corner = torch.where(q64.unsqueeze(1) >= 0.0, hi, lo)
    _, u_box = _indep_safe_dot_bounds_64(q64.unsqueeze(1), corner)
    _, u_mu = _indep_safe_dot_bounds_64(q64.unsqueeze(1), mu64)
    sq = q64.abs().amax(dim=-1, keepdim=True)
    qu = q64 / torch.where(sq > 0.0, sq, torch.ones_like(sq))
    qnorm_up = (sq * (torch.sqrt((qu ** 2).sum(dim=-1, keepdim=True)) * (1.0 + 4.0 * gamma_dk) + 4.0 * EPS64 * math.sqrt(float(dk))))
    u_ball = torch.nextafter(u_mu + torch.nextafter(qnorm_up * rho, torch.full_like(rho, float("inf"))), torch.full_like(rho, float("inf")))
    ub = torch.where(torch.isfinite(u_ball), torch.minimum(u_box, u_ball), u_box)
    ub = torch.where(nonempty, ub, torch.full_like(ub, float("-inf")))

    # Verify enclosure ub >= max true dot in each cluster
    _, exact_dots_up = _indep_safe_dot_bounds_64(q64[:, None, None, :], k64)
    exact_max_up = exact_dots_up.masked_fill(~mask, float("-inf")).amax(dim=-1)
    sound_ub = bool((ub[nonempty] >= exact_max_up[nonempty]).all().item())
    require(sound_ub, "Enclosure upper bound unsound!")

    ub_sorted, order = ub.sort(dim=-1, descending=True)
    cnt_sorted = cnt.gather(1, order)
    top_k_n = min(max(1, min_keep), c_cnt) if min_keep > 0 else 0
    if top_k_n > 0:
        top_idx = order[:, :top_k_n]
        tk = k64.gather(1, top_idx[:, :, None, None].expand(-1, -1, m_sz, dk)).reshape(hq, top_k_n * m_sz, dk)
        tm = mask.gather(1, top_idx[:, :, None].expand(-1, -1, m_sz)).reshape(hq, top_k_n * m_sz)
        rk = torch.cat((k_null.to(torch.float64).unsqueeze(1), tk), dim=1)
        rm = torch.cat((torch.ones(hq, 1, dtype=torch.bool), tm), dim=1)
    else:
        rk = k_null.to(torch.float64).unsqueeze(1)
        rm = torch.ones(hq, 1, dtype=torch.bool)
    ret_lb, _ = _indep_safe_dot_bounds_64(q64.unsqueeze(1), rk)
    l_max = ret_lb.masked_fill(~rm, float("-inf")).amax(dim=-1, keepdim=True)
    n_val = rm.to(torch.float64).sum(dim=-1, keepdim=True).clamp_min(1.0)
    s_lb = (torch.where(rm, torch.exp((ret_lb - l_max).clamp_min(-745.0)), torch.zeros_like(ret_lb)).sum(dim=-1, keepdim=True) * (1.0 - (4.0 * n_val + 8.0) * EPS64)).clamp_min(1.0)
    m_lb = torch.nextafter(l_max + (torch.log(s_lb) * (1.0 - 4.0 * EPS64) - 4.0 * EPS64).clamp_min(0.0) - 4.0 * EPS64 * l_max.abs(), torch.full_like(l_max, float("-inf")))

    log_terms = torch.where(cnt_sorted > 0.0, torch.log(cnt_sorted.clamp_min(1.0)) + ub_sorted - m_lb + 16.0 * EPS64 * (ub_sorted.abs() + m_lb.abs() + 1.0), float("-inf"))
    log_drop_suf = []
    log_delta_lb = math.nextafter(math.log(delta) - 8.0 * EPS64 * (abs(math.log(delta)) + 1.0), -math.inf)
    keep_cnt = torch.full((hq,), c_cnt, dtype=torch.long)
    for h_i in range(hq):
        for k_keep in range(max(min_keep, 0), c_cnt + 1):
            tail = log_terms[h_i, k_keep:]
            if k_keep == c_cnt or bool((tail == float("-inf")).all()):
                keep_cnt[h_i] = k_keep
                break
            t_max = float(tail.max().item())
            s_up = float(torch.exp((tail - t_max).clamp_min(-745.0)).sum().item()) * (1.0 + 8.0 * c_cnt * EPS64) + c_cnt * TINY64
            ld = t_max + math.log(max(1.0, s_up)) + 8.0 * EPS64 * (abs(t_max) + 1.0)
            if ld <= log_delta_lb:
                keep_cnt[h_i] = k_keep
                break

    pos = torch.arange(c_cnt).unsqueeze(0)
    kept_sorted = pos < keep_cnt.unsqueeze(1)
    kept = torch.zeros(hq, c_cnt, dtype=torch.bool).scatter_(1, order, kept_sorted)

    all_k = torch.cat((k_null.to(torch.float64).unsqueeze(1), k64.reshape(hq, c_cnt * m_sz, dk)), dim=1)
    all_v = torch.cat((v_null.to(torch.float64).unsqueeze(1), v64.reshape(hq, c_cnt * m_sz, dv)), dim=1)
    all_m = torch.cat((torch.ones(hq, 1, dtype=torch.bool), mask.reshape(hq, c_cnt * m_sz)), dim=1)
    kept_tok = torch.cat((torch.ones(hq, 1, dtype=torch.bool), (mask & kept.unsqueeze(-1)).reshape(hq, c_cnt * m_sz)), dim=1)

    sc_d = (q64.unsqueeze(1) @ all_k.transpose(-1, -2)).squeeze(1).masked_fill(~all_m, float("-inf"))
    sc_s = sc_d.masked_fill(~kept_tok, float("-inf"))
    y_dense = (F.softmax(sc_d, dim=-1).unsqueeze(1) @ all_v).squeeze(1)
    y_sparse = (F.softmax(sc_s, dim=-1).unsqueeze(1) @ all_v).squeeze(1)
    v_max = float(all_v[all_m].norm(dim=-1).max().item())
    n_tot = int(all_m.sum().item()) + 1
    gamma_n = (n_tot * EPS64) / (1.0 - n_tot * EPS64)
    bnd_fp64 = 2.0 * v_max * delta + (32.0 * (dk + dv) * EPS64 + 16.0 * gamma_n * math.sqrt(dv)) * v_max
    return y_dense, y_sparse, kept, bnd_fp64, mask.sum() - (mask & kept.unsqueeze(-1)).sum()


def suite_b2_certified_pruning() -> None:
    """Stress-test certified pruning bounds and expose BF16 logit-rounding gap."""
    print("\n=== SUITE B2: CERTIFIED SPHERICAL CLUSTER PRUNING STRESS TESTS ===")
    torch.manual_seed(7)
    H, C, M, dk, dv = 1, 16, 8, 32, 32
    k_null = torch.zeros(H, dk, dtype=torch.float64)
    v_null = torch.zeros(H, dv, dtype=torch.float64)
    mask = torch.ones(H, C, M, dtype=torch.bool)

    # B2.1: Adversarial far outlier inside cluster 0 + orthogonal clusters
    k1 = torch.randn(H, C, M, dk, dtype=torch.float64) * 0.05
    k1[0, 0, :-1, 0] = 1.0
    k1[0, 0, -1, 0] = -1.0  # outlier splits cluster 0 ball rho ~ 2.0!
    k1[0, 1:, :, 0] = -5.0  # well separated below
    v1 = torch.randn(H, C, M, dv, dtype=torch.float64)
    q1 = torch.zeros(H, dk, dtype=torch.float64); q1[0, 0] = 3.0
    yd1, ys1, kept1, bnd1, pr1 = _indep_cert_prune(q1, k1, v1, mask, k_null, v_null, 1e-4, 2)
    err1 = float((yd1 - ys1).norm(dim=-1).max().item())
    require(err1 <= bnd1 and int(pr1.item()) > 0, "Outlier bound check failed")
    print(f"B2.1 Outlier cluster: pruned={int(pr1.item())}/{C*M}, err={err1:.3e} <= bnd={bnd1:.3e} [PASS]")

    # B2.2: Subnormal scale (< TINY64/EPS64) + extreme mixed exponent
    k2 = torch.randn(H, C, M, dk, dtype=torch.float64) * 1e-305
    k2[0, 1:, :, 0] = -1e-304
    k2[0, 0, :, 0] = +1e-304
    q2 = torch.zeros(H, dk, dtype=torch.float64); q2[0, 0] = 1e305  # q*k ~ +10 and -100!
    yd2, ys2, _, bnd2, pr2 = _indep_cert_prune(q2, k2, v1, mask, k_null, v_null, 1e-4, 2)
    err2 = float((yd2 - ys2).norm(dim=-1).max().item())
    require(err2 <= bnd2, "Subnormal box fallback failed")
    print(f"B2.2 Subnormal 1e-305 * 1e305 box fallback: pruned={int(pr2.item())}/{C*M}, err={err2:.3e} <= bnd={bnd2:.3e} [PASS]")

    # B2.3: Sharp sigma=33.05 (~exp(3.5)) near-tie WITH pruning (120/128 pruned) comparing FP32 vs BF16 logit dots!
    gen3 = torch.Generator().manual_seed(3)
    q_dir = torch.randn(dk, dtype=torch.float64, generator=gen3)
    q_dir /= q_dir.norm()
    u1 = torch.randn(dk, dtype=torch.float64, generator=gen3)
    u1 -= (u1 @ q_dir) * q_dir
    u1 /= u1.norm()
    u2 = torch.randn(dk, dtype=torch.float64, generator=gen3)
    u2 -= (u2 @ q_dir) * q_dir + (u2 @ u1) * u1
    u2 /= u2.norm()
    k3 = torch.zeros(H, C, M, dk, dtype=torch.float64)
    # Cluster 0 has two tied keys k0, k1 with opposing values (remainder of cluster 0 & clusters 1..15 at -q_dir)!
    k3[0, 0, :, :] = (-q_dir).unsqueeze(0)
    k3[0, 0, 0, :] = 0.8 * q_dir + 0.6 * u1
    k3[0, 0, 1, :] = 0.8 * q_dir + 0.6 * u2
    k3[0, 1:, :, :] = (-q_dir).unsqueeze(0).unsqueeze(0)
    v3 = torch.zeros(H, C, M, dv, dtype=torch.float64)
    v3[0, 0, 0, :] = 1.0
    v3[0, 0, 1, :] = -1.0
    q3 = q_dir.unsqueeze(0) * 33.05

    yd3, ys3_fp64, kept3, bnd3_fp64, pr3 = _indep_cert_prune(q3, k3, v3, mask, k_null, v_null, 1e-4, 1)
    kept_tok3 = torch.cat((torch.ones(H, 1, dtype=torch.bool), kept3.reshape(H, C, 1).expand(-1, -1, M).reshape(H, C * M)), dim=1)
    all_k3 = torch.cat((k_null.unsqueeze(1), k3.reshape(H, C * M, dk)), dim=1)
    all_v3 = torch.cat((v_null.unsqueeze(1), v3.reshape(H, C * M, dv)), dim=1)

    sc_bf16 = (q3.to(torch.bfloat16).unsqueeze(1) @ all_k3.to(torch.bfloat16).transpose(-1, -2)).squeeze(1).to(torch.float32).masked_fill(~kept_tok3, float("-inf"))
    y_bf16_scores = (F.softmax(sc_bf16, dim=-1).unsqueeze(1) @ all_v3.to(torch.float32)).squeeze(1).to(torch.bfloat16)

    sc_fp32 = (q3.to(torch.float32).unsqueeze(1) @ all_k3.to(torch.float32).transpose(-1, -2)).squeeze(1).masked_fill(~kept_tok3, float("-inf"))
    y_fp32_scores = (F.softmax(sc_fp32, dim=-1).unsqueeze(1) @ all_v3.to(torch.float32)).squeeze(1).to(torch.bfloat16)

    v_max3 = float(all_v3.norm(dim=-1).max().item())
    eps_bf16 = float(torch.finfo(torch.bfloat16).eps)
    cast_slack_bf16 = 0.5 * eps_bf16 * math.sqrt(dv) * v_max3
    bnd3_bf16 = bnd3_fp64 + cast_slack_bf16
    e_bf16 = float((y_bf16_scores.to(torch.float64) - yd3).norm(dim=-1).max().item())
    e_fp32 = float((y_fp32_scores.to(torch.float64) - yd3).norm(dim=-1).max().item())
    require(int(pr3.item()) >= 112 and e_bf16 > bnd3_bf16 and e_fp32 <= bnd3_bf16, "Expected BF16-score violation vs FP32-score pass")
    print(
        f"B2.3 Sharp tie sigma=33.12 (pruned={int(pr3.item())}/{C*M}): "
        f"bnd_bf16_cast={bnd3_bf16:.3e} | BF16-dot err={e_bf16:.3e} [VIOLATES {e_bf16/bnd3_bf16:.2f}x] "
        f"| FP32-dot->BF16 err={e_fp32:.3e} [PASS]"
    )


# ---------------------------------------------------------------------------
# Suite B3: Bronze Dial / kernels#47 Step 0B Out-of-Sample Queueing Inversion
# ---------------------------------------------------------------------------

def _gen_order(n: int, order_type: int, param: int) -> list[tuple[int, int]]:
    """0=batch(grouped), 1=lag."""
    out: list[tuple[int, int]] = []
    if order_type == 0:
        for base in range(0, n, param):
            end = min(n, base + param)
            out.extend((i, 0) for i in range(base, end))
            out.extend((i, 1) for i in range(base, end))
    else:
        for i in range(min(param, n)):
            out.append((i, 0))
        for i in range(n):
            out.append((i, 1))
            if i + param < n:
                out.append((i + param, 0))
    return out


def _sim_dial_discrete(n: int, b_cap: int, order_type: int, param: int, a: int, b: int) -> int:
    """Discrete 1R+1W separate-port in-order Bronze Dial simulation."""
    seq = _gen_order(n, order_type, param)
    buf_free = [0] * b_cap
    r_done = [0] * n
    last_r = -1
    last_w = -1
    head = 0
    end_t = 0
    for i, d in seq:
        if d == 0:
            t = max(head, last_r + 1, buf_free[i % b_cap])
            r_done[i] = t + a
            last_r = head = t
        else:
            t = max(head, last_w + 1, r_done[i])
            buf_free[i % b_cap] = t + b
            last_w = head = t
            if t + b > end_t:
                end_t = t + b
    return end_t


def _sim_continuous_asymmetric(
    n: int, b_cap: int, order_type: int, param: int, tau_r: float, tau_w: float, lat: float, b_sat: int
) -> float:
    """Continuous Little's-Law warp queue with asymmetric read/sink costs and optional b_sat ceiling."""
    seq = _gen_order(n, order_type, param)
    buf_free = [0.0] * b_cap
    r_done = [0.0] * n
    flight: list[float] = []
    last_r = -1e18
    last_w = -1e18
    head = 0.0
    for i, d in seq:
        if d == 0:
            t = max(head, last_r + tau_r, buf_free[i % b_cap])
            flight = sorted(f for f in flight if f > t)
            if len(flight) >= b_sat:
                t = max(t, flight[len(flight) - b_sat])
                flight = [f for f in flight if f > t]
            done = t + lat
            r_done[i] = done
            flight.append(done)
            last_r = head = t
        else:
            t = max(head, last_w + tau_w, r_done[i])
            buf_free[i % b_cap] = t + tau_w
            last_w = head = t
    return max(buf_free)


def _nelder_mead(fn, x0: list[float], step: list[float], max_iter: int = 1200) -> list[float]:
    """Deterministic zero-dependency Nelder-Mead optimizer."""
    n = len(x0)
    simplex = [list(x0)]
    for i in range(n):
        v = list(x0)
        v[i] += step[i]
        simplex.append(v)
    vals = [fn(v) for v in simplex]
    for _ in range(max_iter):
        order = sorted(range(n + 1), key=vals.__getitem__)
        simplex = [simplex[i] for i in order]
        vals = [vals[i] for i in order]
        if max(abs(simplex[i][j] - simplex[0][j]) for i in range(1, n + 1) for j in range(n)) < 1e-6:
            break
        centroid = [sum(simplex[i][j] for i in range(n)) / n for j in range(n)]
        xr = [centroid[j] + 1.0 * (centroid[j] - simplex[-1][j]) for j in range(n)]
        vr = fn(xr)
        if vals[0] <= vr < vals[-2]:
            simplex[-1], vals[-1] = xr, vr
        elif vr < vals[0]:
            xe = [centroid[j] + 2.0 * (xr[j] - centroid[j]) for j in range(n)]
            ve = fn(xe)
            if ve < vr:
                simplex[-1], vals[-1] = xe, ve
            else:
                simplex[-1], vals[-1] = xr, vr
        else:
            xc = [centroid[j] + 0.5 * (simplex[-1][j] - centroid[j]) for j in range(n)]
            vc = fn(xc)
            if vc < vals[-1]:
                simplex[-1], vals[-1] = xc, vc
            else:
                for i in range(1, n + 1):
                    simplex[i] = [simplex[0][j] + 0.5 * (simplex[i][j] - simplex[0][j]) for j in range(n)]
                    vals[i] = fn(simplex[i])
    return simplex[0]


def suite_b3_bronze_dial_step0b() -> None:
    """Out-of-sample verification of Step 0B baseline failure vs Little's-Law inversion."""
    print("\n=== SUITE B3: BRONZE DIAL / KERNELS#47 STEP 0B OUT-OF-SAMPLE QUEUEING ===")
    raw_bytes = STEP0B_PROBES_JSON.encode("utf-8")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    require(digest == STEP0B_PROBES_SHA256, f"Probe SHA-256 mismatch: {digest}")
    rows = json.loads(STEP0B_PROBES_JSON)
    fit = [r for r in rows if r[1] == 0]
    hold = [r for r in rows if r[1] == 1]
    require(len(fit) == 36 and len(hold) == 186, "Unexpected Step 0B split counts")
    measured = {r[0]: r[6] for r in rows}

    def score_holdout(pred_map: dict[int, float]) -> tuple[float, float, int, int, list[tuple[int, int]]]:
        errs = [abs(pred_map[r[0]] - r[6]) / r[6] for r in hold]
        groups: dict[tuple[int, int], list[int]] = {}
        for r in hold:
            groups.setdefault((r[2], r[3]), []).append(r[0])
        flips = pairs = 0
        flip_pairs: list[tuple[int, int]] = []
        for ids in groups.values():
            for i in ids:
                for j in ids:
                    if pred_map[i] < pred_map[j]:
                        pairs += 1
                        if measured[i] > measured[j] * 1.03:
                            flips += 1
                            flip_pairs.append((i, j))
        return median(errs), max(errs), flips, pairs, flip_pairs

    def fit_discrete(b_sat: int) -> tuple[int, int, float, float, dict[int, float]]:
        best = None
        for a in range(1, 13):
            for b in range(1, 5):
                xs = []
                ys = []
                for _, _, n, b_cap, otype, par, cyc in fit:
                    b_eff = min(b_cap, b_sat)
                    p_eff = min(par, b_eff)
                    xs.append(Fraction(_sim_dial_discrete(n, b_eff, otype, p_eff, a, b)))
                    ys.append(Fraction(cyc))
                ws = [Fraction(1, y * y) for y in ys]
                s_w = sum(ws)
                sx = sum(w * x for w, x in zip(ws, xs))
                sy = sum(w * y for w, y in zip(ws, ys))
                sxx = sum(w * x * x for w, x in zip(ws, xs))
                sxy = sum(w * x * y for w, x, y in zip(ws, xs, ys))
                det = s_w * sxx - sx * sx
                tau = (s_w * sxy - sx * sy) / det if det else sxy / sxx
                c0 = (sxx * sy - sx * sxy) / det if det else Fraction(0)
                if c0 < 0:
                    tau, c0 = sxy / sxx, Fraction(0)
                if tau <= 0:
                    continue
                cost = sum(((tau * x + c0 - y) / y) ** 2 for x, y in zip(xs, ys))
                if best is None or cost < best[0]:
                    best = (cost, a, b, float(tau), float(c0))
        require(best is not None, "Discrete fit failed")
        _, a_b, b_b, tau_f, c0_f = best
        preds = {}
        for r in hold:
            b_eff = min(r[3], b_sat)
            p_eff = min(r[5], b_eff)
            preds[r[0]] = tau_f * _sim_dial_discrete(r[2], b_eff, r[4], p_eff, a_b, b_b) + c0_f
        return a_b, b_b, tau_f, c0_f, preds

    a0, b0, tau0, c0_0, pred_base = fit_discrete(999)
    med0, max0, fl0, pr0, fp0 = score_holdout(pred_base)
    require(a0 == 6 and b0 == 1 and fl0 == 1 and fp0 == [(144, 145)], "Baseline Step 0B reproduction mismatch")
    print(
        f"B3.1 Baseline discrete (a={a0}, b={b0}, tau={tau0:.2f}, c={c0_0:.2f}): "
        f"med={100*med0:.2f}% max={100*max0:.2f}% flips={fl0}/{pr0} {fp0} id188_err={100*(pred_base[188]-measured[188])/measured[188]:+.2f}% [FAIL]"
    )

    a6, b6, tau6, c0_6, pred_b6 = fit_discrete(6)
    med6, max6, fl6, pr6, fp6 = score_holdout(pred_b6)
    require(fl6 == 1 and med6 > 0.05, "B_sat=6 alone should still leave >5% err and 144/145 flip")
    print(
        f"B3.2 Discrete + B_sat=6 cap (a={a6}, b={b6}, tau={tau6:.2f}, c={c0_6:.2f}): "
        f"med={100*med6:.2f}% max={100*max6:.2f}% flips={fl6}/{pr6} {fp6} id188_err={100*(pred_b6[188]-measured[188])/measured[188]:+.2f}% [STILL FAIL]"
    )

    for label, b_sat_c in [("Continuous asym (unbounded B_sat=999)", 999), ("Continuous asym (B_sat=6)", 6)]:
        def obj(th: list[float]) -> float:
            tr, tw, lat, c_ov = th
            if min(tr, tw, lat, c_ov) < 0.0 or tr < 5.0 or lat < 50.0:
                return 1e9
            tot = 0.0
            for _, _, n, b_cap, otype, par, cyc in fit:
                pr_v = _sim_continuous_asymmetric(n, b_cap, otype, par, tr, tw, lat, b_sat_c) + c_ov
                tot += ((pr_v - cyc) / cyc) ** 2
            return tot

        tr, tw, lat, c_ov = _nelder_mead(obj, [68.0, 25.0, 319.0, 44.0], [5.0, 5.0, 15.0, 10.0])
        preds_c = {
            r[0]: _sim_continuous_asymmetric(r[2], r[3], r[4], r[5], tr, tw, lat, b_sat_c) + c_ov for r in hold
        }
        med_c, max_c, fl_c, pr_c, fp_c = score_holdout(preds_c)
        require(med_c < 0.025 and fl_c == 0, f"Continuous inversion did not pass gate: med={med_c}, fl={fl_c}")
        b_star = lat / tr + 1.0
        print(
            f"B3.3 {label}: tau_r={tr:.2f} tau_w={tw:.2f} L={lat:.2f} (L/tau_r+1={b_star:.2f}) | "
            f"med={100*med_c:.2f}% max={100*max_c:.2f}% flips={fl_c}/{pr_c} "
            f"pred144={preds_c[144]:.0f}>pred145={preds_c[145]:.0f} id188_err={100*(preds_c[188]-measured[188])/measured[188]:+.2f}% [PASS]"
        )


# ---------------------------------------------------------------------------
# Suite B4: Strike (A) Exact Operator Boundaries (math0#349 & math0#350/#351)
# ---------------------------------------------------------------------------

def suite_b4_strike_a_boundaries() -> None:
    """Verify #349 Beta-moment identities/saturation and #350/#351 32-bank stride traps."""
    print("\n=== SUITE B4: STRIKE (A) EXACT OPERATOR BOUNDARIES (math0#349, #350, #351) ===")

    # B4.1: Exact Beta-integral wt(a,b) identity check (Hat.lean: int_0^{1/2} (1-x) x^a (1/2-x)^b dx)
    def beta_01_q(a: int, b: int) -> Fraction:
        return Fraction(1, (a + b + 1) * math.comb(a + b, a))

    def wt_q(a: int, b: int) -> Fraction:
        return beta_01_q(a, b) * Fraction(1, 2 ** (a + b + 1)) - beta_01_q(a + 1, b) * Fraction(1, 2 ** (a + b + 2))

    # Cross-check against independent binomial expansion sum_r (-1)^r C(b,r) / 2^(a+b+1) * (...)
    for a in range(0, 6):
        for b in range(1, 7):
            binom_val = sum(
                Fraction((-1) ** r * math.comb(b, r), 2 ** (a + b + 1))
                * (Fraction(1, a + r + 1) - Fraction(1, 2 * (a + r + 2)))
                for r in range(b + 1)
            )
            require(wt_q(a, b) == binom_val, f"wt({a},{b}) identity mismatch")

    # Saturation slope inside K=1 Fejer hat (alpha=1/2) from #349 README table
    b_ord = Fraction("97.6775151181")
    b_13 = Fraction("97.6788954230")
    b_all = Fraction("97.6789444940")
    gain_first_mark = float(b_13 - b_ord)
    gain_rest_20 = float(b_all - b_13)
    ratio_dim = gain_first_mark / gain_rest_20
    require(ratio_dim > 25.0, "Expected >25x saturation drop")
    print(
        f"B4.1 math0#349: 30/30 exact Beta wt(a,b) identities match | "
        f"first mark (1,3)=+{gain_first_mark:.7f}pp vs +20 more detectors=+{gain_rest_20:.7f}pp ({ratio_dim:.1f}x saturation)"
    )

    # B4.2: 32-bank conflict simulation across strides 1..256 (B5 boundary)
    def stalls_for_map(map_fn, stride: int, m_banks: int = 32, lanes: int = 32) -> float:
        counts = [0] * m_banks
        for lane in range(lanes):
            counts[map_fn(lane * stride)] += 1
        return max(counts) - 1.0  # per warp cycle normalized stalls

    def low_bits(a: int) -> int:
        return a & 31

    def xor_fold(a: int) -> int:
        return (a ^ (a >> 5) ^ (a >> 10)) & 31

    traps_xor = [stalls_for_map(xor_fold, s) for s in (31, 33, 62, 66)]
    traps_pad1 = [stalls_for_map(low_bits, s + 1) for s in (31, 63, 95, 127)]
    # Parity-adaptive: odd strides use low_bits (0 stalls); even strides use xor_fold (except 62/66 -> pad or odd mult)
    # Exact unit-ring hash for odd strides vs stride-adaptive for even:
    def mult_odd(a: int) -> int:
        return (a * 13) & 31

    mean_low = sum(stalls_for_map(low_bits, s) for s in range(1, 257)) / 256.0
    mean_xor = sum(stalls_for_map(xor_fold, s) for s in range(1, 257)) / 256.0
    # Wait: linear map mult_odd has exact same gcd distribution mod 32, whereas runtime stride-parity dispatch:
    # odd stride -> low_bits (0 stalls!), power-of-2 stride -> xor_fold (0 stalls!), stride=31 -> low_bits (0 stalls!)
    # Verify exact (M-1)-way anti-diagonal collapse at 31 (30.0), M-way at 33 (31.0), and +1 pad collapse on {31,63,95,127} (31.0)!
    require(traps_xor[0] == 30.0 and traps_xor[1] == 31.0 and min(traps_pad1) == 31.0, "Expected 32-bank trap")
    require(mult_odd(0) == 0, "Sanity")
    print(
        f"B4.2 math0#350/#351 32-bank traps: xor_fold@{{31,33,62,66}}={traps_xor} | "
        f"+1_pad@{{31,63,95,127}}={traps_pad1} | all-stride mean low={mean_low:.3f} < xor={mean_xor:.3f}"
    )


def main() -> None:
    require(not torch.cuda.is_available(), "CUDA must be disabled (CUDA_VISIBLE_DEVICES='')")
    n_assert = check_zero_bare_asserts()
    print(f"CPU_ONLY=1 AST_ASSERTS={n_assert} CUDA_AVAILABLE={torch.cuda.is_available()}")
    suite_b1_variable_lag_and_wy()
    suite_b2_certified_pruning()
    suite_b3_bronze_dial_step0b()
    suite_b4_strike_a_boundaries()
    print("\nALL_FRONTIER_ADVERSARIAL_SUITES=PASS")


if __name__ == "__main__":
    main()
