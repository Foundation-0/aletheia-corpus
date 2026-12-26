"""Quantized-manifold-locked W4 1-layer speculative tree drafter (MLS-W4 / CrystalSpec).

Contents:
  * W4A16_g128 symmetric quantization (clip-search scales), exact uint32 K-major
    packing and the verified V5 FP16 mantissa-deposit unpack (0x6400, -1031).
  * T1 Turing-1948 Q2: H_128 rotation + diagonal equilibration + block-trace order
    + intra-block-128 pivoted Cholesky-GPTQ error feedback, un-permuted back to
    natural order before packing (0 gather instructions at decode; LPI332_TURING_NEON).
  * O(L) W4-restore-in-Q2 island screen (pinned L0) + Opus 5.6 exact QPBO knapsack
    (replaces the hardcoded (0, 34, 35) islands; P0 #4).
  * STE W4 linear for DRAFTER QAT TRAINING ONLY (never inside timed bench loops).
  * 1-layer W4 tree drafter trained EXCLUSIVELY on frozen target hidden manifolds,
    16K draft vocab + T2b Good-Turing P_0 = N_1/N OOV fallback.
  * Exact 2x2 counterfactual Delta_lock evaluator (feature-source x inference-target).
  * astra-w6u stopping with the Opus 5.6 corrected denominator T_k = V(M_k) + k*c
    (P0 #5) and the exact global common-threshold lambda* (Dinkelbach) rule.

R4: zero bare asserts; explicit RuntimeError on every violation. CPU-only friendly.
"""
from __future__ import annotations

import math
from fractions import Fraction
from typing import Callable, Optional, Sequence

import torch
from torch import nn
import torch.nn.functional as Fn

from preflight_gate import require
from astra_rank4_head import rms
import qpbo_knapsack_exact as qpbo
import weighted_tree_stopping_exact as wts

W4_LEVELS = 7          # codes in [-7, 7], 15 usable levels (V5: 0..14)
Q2_LEVELS = torch.tensor([-1.5, -0.5, 0.5, 1.5])   # (2q-3)/2, q in {0..3}


# ---------------------------------------------------------------------------
# W4A16_g128 quantization, packing, exact unpack
# ---------------------------------------------------------------------------

def quantize_w4_g128(weight: torch.Tensor, group: int = 128,
                     hessian_diag: Optional[torch.Tensor] = None) -> tuple:
    """Per-output-row, per-group symmetric W4. Returns (codes int8 [N,K], scales fp16 [N,K/g]).

    When hessian_diag is None (uncalibrated/STE), searches conservative clip multipliers
    1 - 0.025*j (j=0..8, alpha in [0.80, 1.00]) to avoid clipping loud-channel weights.
    When hessian_diag is supplied (1-D [K] or 2-D [N, K] activation second moments),
    searches alpha in [0.60, 1.00] (13 pts) + 2 closed-form weighted LS scale refinements,
    minimizing sum_k h_k (w - s*clamp(round(w/s),-7,7))^2 at zero decode tax.
    """
    require(weight.dim() == 2, "w4[quant]: weight must be 2-D (N, K)")
    n, k = weight.shape
    require(group >= 1 and k % group == 0,
            f"w4[quant]: K={k} not divisible by group={group}")
    w = weight.detach().to(torch.float32).reshape(n, k // group, group)
    calibrated = hessian_diag is not None
    if not calibrated:
        h = torch.ones_like(w)
        alphas = [1.0 - 0.025 * j for j in range(9)]
    else:
        hd = hessian_diag.detach().to(device=w.device, dtype=torch.float32)
        if hd.dim() == 1:
            require(hd.shape[0] == k, f"w4[quant]: 1-D hessian_diag len {hd.shape[0]} != K={k}")
            h = hd.reshape(1, k // group, group).clamp_min(1e-12)
        else:
            require(hd.shape == (n, k), "w4[quant]: 2-D hessian_diag shape mismatch")
            h = hd.reshape(n, k // group, group).clamp_min(1e-12)
        alphas = [1.0 - 0.40 * j / 12.0 for j in range(13)]
    amax = w.abs().amax(dim=-1, keepdim=True).clamp_min(1e-7)
    best_err = None
    best_s = None
    for alpha in alphas:
        s = (amax / W4_LEVELS) * alpha
        s = s.to(torch.float16).to(torch.float32).clamp_min(2.0 ** -24)
        q = torch.clamp(torch.round(w / s), -W4_LEVELS, W4_LEVELS)
        err = (h * (w - q * s).pow(2)).sum(dim=-1, keepdim=True)
        if best_err is None:
            best_err, best_s = err, s
        else:
            take = err < best_err
            best_err = torch.where(take, err, best_err)
            best_s = torch.where(take, s, best_s)
    if calibrated:
        for _ in range(2):
            q = torch.clamp(torch.round(w / best_s), -W4_LEVELS, W4_LEVELS)
            num = (h * w * q).sum(dim=-1, keepdim=True)
            den = (h * q * q).sum(dim=-1, keepdim=True).clamp_min(1e-12)
            s_ls = (num / den).abs().clamp_min(2.0 ** -24)
            s_ls = s_ls.to(torch.float16).to(torch.float32).clamp_min(2.0 ** -24)
            q2 = torch.clamp(torch.round(w / s_ls), -W4_LEVELS, W4_LEVELS)
            err2 = (h * (w - q2 * s_ls).pow(2)).sum(dim=-1, keepdim=True)
            take = err2 < best_err
            best_err = torch.where(take, err2, best_err)
            best_s = torch.where(take, s_ls, best_s)
    scales = best_s.squeeze(-1).to(torch.float16)
    codes = torch.clamp(torch.round(w / best_s), -W4_LEVELS, W4_LEVELS)
    return codes.reshape(n, k).to(torch.int8), scales


def quantize_w4_gptq(weight: torch.Tensor, block_hessian: torch.Tensor,
                     group: int = 128, damp: float = 0.01) -> tuple:
    """Zero-runtime-tax offline Act-Order Block-128 Cholesky-GPTQ for symmetric W4.

    block_hessian: (K//group, group, group) activation second-moment blocks E[x_b x_b^T].
    Pivots columns inside each group by descending diagonal (loud channels quantized first
    so quiet channels absorb error), applies exact Schur-complement Cholesky-GPTQ error
    feedback, and scatters codes back to natural order (0 gather, identical striped layout).
    Returns (codes int8 [N,K], scales fp16 [N,K/g]).
    """
    require(weight.dim() == 2, "w4[gptq]: weight must be 2-D (N, K)")
    n, k = weight.shape
    require(group >= 1 and k % group == 0,
            f"w4[gptq]: K={k} not divisible by group={group}")
    nb = k // group
    require(block_hessian.dim() == 3 and block_hessian.shape == (nb, group, group),
            f"w4[gptq]: block_hessian shape {tuple(block_hessian.shape)} != ({nb}, {group}, {group})")
    require(damp > 0.0, "w4[gptq]: damp must be > 0")
    w = weight.detach().to(torch.float32)
    G = block_hessian.detach().to(device=w.device, dtype=torch.float32)
    h_d = G.diagonal(dim1=-2, dim2=-1).clamp_min(1e-12)         # [nb, group]
    _, scales = quantize_w4_g128(w, group=group, hessian_diag=h_d.reshape(k))
    s2 = scales.to(torch.float32)                               # [n, nb]
    perm = torch.argsort(h_d, dim=-1, descending=True, stable=True)  # [nb, group]
    idx_row = perm.unsqueeze(-1).expand(nb, group, group)
    idx_col = perm.unsqueeze(-2).expand(nb, group, group)
    Gp_base = G.gather(1, idx_row).gather(2, idx_col)
    eye = torch.eye(group, device=w.device, dtype=torch.float32).unsqueeze(0)
    mean_d = h_d.mean(dim=-1, keepdim=True).unsqueeze(-1).clamp_min(1e-8)
    Hinv = None
    for d_mul in (1.0, 10.0, 100.0):
        Gp = Gp_base + (damp * d_mul) * mean_d * eye
        try:
            Hinv = torch.linalg.cholesky(torch.linalg.inv(Gp), upper=True)
            break
        except RuntimeError:
            continue
    if Hinv is None:
        return quantize_w4_g128(w, group=group, hessian_diag=h_d.reshape(k))
    wp = w.reshape(n, nb, group).gather(2, perm.unsqueeze(0).expand(n, nb, group)).clone()
    qp = torch.empty(n, nb, group, dtype=torch.int8, device=w.device)
    for i in range(group):
        col = wp[:, :, i]
        q = torch.clamp(torch.round(col / s2), -W4_LEVELS, W4_LEVELS)
        qp[:, :, i] = q.to(torch.int8)
        err = (col - q * s2) / Hinv[:, i, i].unsqueeze(0)
        if i + 1 < group:
            wp[:, :, i + 1:] -= err.unsqueeze(-1) * Hinv[:, i, i + 1:].unsqueeze(0)
    codes = torch.empty_like(qp)
    codes.scatter_(2, perm.unsqueeze(0).expand(n, nb, group), qp)
    return codes.reshape(n, k), scales


def dequantize_w4(codes: torch.Tensor, scales: torch.Tensor) -> torch.Tensor:
    require(codes.dim() == 2 and scales.dim() == 2, "w4[dequant]: expected 2-D codes/scales")
    n, k = codes.shape
    require(scales.shape[0] == n and k % scales.shape[1] == 0,
            "w4[dequant]: scale geometry mismatch")
    group = k // scales.shape[1]
    s = scales.to(torch.float32).repeat_interleave(group, dim=1)
    return codes.to(torch.float32) * s


def pack_w4_uint32(codes: torch.Tensor) -> torch.Tensor:
    """K-major uint32 words w[k, n//8] = sum_j (q[k, n+j]+7) << 4j (V5 layout).

    Returned as int32 bit patterns (torch.uint32-compatible via .view(torch.uint32)).
    """
    require(codes.dim() == 2, "w4[pack]: codes must be 2-D (N, K)")
    n, k = codes.shape
    require(n % 8 == 0, f"w4[pack]: N={n} not divisible by 8")
    require(bool(((codes >= -W4_LEVELS) & (codes <= W4_LEVELS)).all()),
            "w4[pack]: code outside [-7, 7]")
    c = (codes.to(torch.int64) + W4_LEVELS).transpose(0, 1)      # [K, N] in [0, 14]
    words = torch.zeros(k, n // 8, dtype=torch.int64, device=codes.device)
    for j in range(8):
        words |= c[:, j::8] << (4 * j)
    return words.to(torch.int32)


def unpack_w4_words(words: torch.Tensor, n: int) -> torch.Tensor:
    """Inverse of pack_w4_uint32 -> codes [N, K] in [-7, 7]."""
    require(words.dim() == 2 and words.shape[1] == n // 8 and n % 8 == 0,
            "w4[unpack]: word geometry mismatch")
    w = words.to(torch.int64)
    k = w.shape[0]
    cols = torch.empty(k, n, dtype=torch.int64, device=words.device)
    for j in range(8):
        cols[:, j::8] = (w >> (4 * j)) & 15
    return (cols - W4_LEVELS).transpose(0, 1).to(torch.int8)


def unpack_w4_fp16_bitcast(words: torch.Tensor) -> torch.Tensor:
    """Exact V5 mantissa deposit: (nibble | 0x6400) bitcast FP16 - 1031 == code - 7.

    words [K, N//8] -> FP16 values [K, N] with ZERO rounding error (ULP at 1024 is 1).
    """
    w = words.to(torch.int32)
    k, nw = w.shape
    out = torch.empty(k, nw * 8, dtype=torch.float16, device=words.device)
    for j in range(8):
        nib = (w >> (4 * j)) & 15
        bits = (nib | 0x6400).to(torch.int16).view(torch.float16)
        out[:, j::8] = bits - 1031.0
    return out


def unpack_q2_fp16_bitcast(codes: torch.Tensor) -> torch.Tensor:
    """Exact 4-level Q2 unpack: ((c<<1)|0x6400) bitcast FP16 - 1027 -> {-3,-1,+1,+3}."""
    require(bool(((codes >= 0) & (codes <= 3)).all()), "q2[unpack]: code outside {0..3}")
    c = codes.to(torch.int32)
    bits = ((c << 1) | 0x6400).to(torch.int16).view(torch.float16)
    return bits - 1027.0


def quantize_q2_4level(weight: torch.Tensor, group: int = 128) -> tuple:
    """RTN 4-level symmetric Q2 BASELINE (kept only as the T1 comparison null).

    Returns (codes uint8 [N,K] in {0..3}, scales fp16 [N,K/g] = 0.5*s_g).
    Deployment Q2 must use quantize_q2_turing (P0 #4: unrotated RTN collapsed PPL).
    """
    require(weight.dim() == 2, "q2[quant]: weight must be 2-D (N, K)")
    n, k = weight.shape
    require(group >= 1 and k % group == 0, f"q2[quant]: K={k} not divisible by group={group}")
    w = weight.detach().to(torch.float32).reshape(n, k // group, group)
    amax = w.abs().amax(dim=-1, keepdim=True).clamp_min(1e-7)
    levels = Q2_LEVELS.to(w.device)
    best_err, best_s, best_q = None, None, None
    for j in range(9):
        s_g = (amax / 1.5) * (1.0 - 0.025 * j)
        vals = s_g.unsqueeze(-1) * levels                     # [n, g, 1, 4]
        dist = (w.unsqueeze(-1) - vals).pow(2)                # [n, g, group, 4]
        err, idx = dist.min(dim=-1)
        err = err.sum(dim=-1, keepdim=True)
        if best_err is None:
            best_err, best_s, best_q = err, s_g, idx
        else:
            take = err < best_err
            best_err = torch.where(take, err, best_err)
            best_s = torch.where(take, s_g, best_s)
            best_q = torch.where(take, idx, best_q)
    scales = (0.5 * best_s.squeeze(-1)).to(torch.float16)
    return best_q.reshape(n, k).to(torch.uint8), scales


# ---------------------------------------------------------------------------
# T1 Turing-1948: H_128 + equilibration + block-trace / intra-block pivoted GPTQ
# ---------------------------------------------------------------------------

def hadamard_128() -> torch.Tensor:
    """Normalized symmetric Sylvester H_128 (orthogonal: H @ H == I)."""
    h = torch.ones(1, 1)
    while h.shape[0] < 128:
        h = torch.cat([torch.cat([h, h], 1), torch.cat([h, -h], 1)], 0)
    return h / math.sqrt(128.0)


def rotate_blocks(x: torch.Tensor, H: torch.Tensor) -> torch.Tensor:
    """Block-diagonal H_128 rotation on the last dim (K % 128 == 0)."""
    require(x.shape[-1] % 128 == 0, "t1[rotate]: last dim not divisible by 128")
    shape = x.shape
    return (x.reshape(*shape[:-1], shape[-1] // 128, 128)
            @ H.to(device=x.device, dtype=x.dtype)).reshape(shape)


def quantize_q2_turing(weight: torch.Tensor, hessian: Optional[torch.Tensor] = None,
                       damp: float = 0.01) -> tuple:
    """T1 Turing Q2 on H_128-rotated weights (LPI332_TURING_NEON section 2.2).

    Per 128-block: diagonal equilibration D^{-1/2} G D^{-1/2}, blocks processed in
    descending block-trace order, columns inside each block in descending equilibrated
    diagonal (pivoting), Cholesky-GPTQ error feedback in the equilibrated space.
    Codes are un-permuted back to natural order (0 gather at decode). Activations
    must be H_128-rotated online (Q2TuringLinear does this; G3 fuses it later).

    Returns (codes uint8 [N,K] in rotated domain, scales fp16 [N,K//128]).
    """
    require(weight.dim() == 2, "t1[quant]: weight must be 2-D (N, K)")
    n, k = weight.shape
    require(k % 128 == 0, f"t1[quant]: K={k} not divisible by 128")
    require(damp > 0.0, "t1[quant]: damp must be > 0")
    w = weight.detach().to(torch.float32)
    H = hadamard_128().to(w.device)
    nb = k // 128
    w_rot = rotate_blocks(w, H)
    if hessian is None:
        G_rot = torch.eye(k, device=w.device)
    elif hessian.dim() == 3:
        require(hessian.shape == (nb, 128, 128), "t1[quant]: block hessian shape")
        Gb_rot = torch.einsum("ai,bij,cj->bac", H, hessian.to(device=w.device, dtype=torch.float32), H)
        G_rot = torch.zeros(k, k, device=w.device)
        for b in range(nb):
            G_rot[b * 128:(b + 1) * 128, b * 128:(b + 1) * 128] = Gb_rot[b]
    else:
        G = hessian.detach().to(device=w.device, dtype=torch.float32)
        require(G.shape == (k, k), "t1[quant]: hessian must be (K, K)")
        G_rot = torch.einsum("ab,ibjc,dc->iajd", H, G.view(nb, 128, nb, 128), H).reshape(k, k)
    levels = torch.tensor([-3.0, -1.0, 1.0, 3.0], device=w.device)
    codes = torch.zeros(n, k, dtype=torch.uint8, device=w.device)
    scales = torch.zeros(n, nb, dtype=torch.float16, device=w.device)
    traces = [float(G_rot[b * 128:(b + 1) * 128, b * 128:(b + 1) * 128].diagonal().sum())
              for b in range(nb)]
    order = sorted(range(nb), key=lambda b: (-traces[b], b))
    eye = torch.eye(128, device=w.device)
    for b in order:
        sl = slice(b * 128, (b + 1) * 128)
        Gb = G_rot[sl, sl]
        diag = Gb.diagonal().clamp_min(1e-8)
        d = diag.sqrt()
        G_eq = Gb / (d[:, None] * d[None, :])
        perm = torch.argsort(diag, descending=True, stable=True)
        Wb = w_rot[:, sl]
        _, s_stored = quantize_q2_4level(Wb, group=128)        # [n, 1] clip-search scale
        s_row = s_stored.to(torch.float32).squeeze(-1)
        dp = d[perm]
        Gp = G_eq[perm][:, perm]
        Gd = Gp + damp * float(Gp.diagonal().mean().clamp_min(1e-8)) * eye
        Hinv = torch.linalg.cholesky(torch.linalg.inv(Gd), upper=True)
        W_eq = Wb[:, perm] * dp[None, :]
        q_perm = torch.zeros(n, 128, dtype=torch.uint8, device=w.device)
        for i in range(128):
            col = W_eq[:, i]
            grid = s_row[:, None] * levels[None, :] * dp[i]    # [n, 4]
            idx = (col[:, None] - grid).abs().argmin(dim=-1)
            q_eq = grid.gather(1, idx[:, None]).squeeze(1)
            q_perm[:, i] = idx.to(torch.uint8)
            err = (col - q_eq) / Hinv[i, i]
            if i + 1 < 128:
                W_eq[:, i + 1:] -= err[:, None] * Hinv[i, i + 1:][None, :]
        blk = torch.empty(n, 128, dtype=torch.uint8, device=w.device)
        blk[:, perm] = q_perm                                  # un-permute (0 decode tax)
        codes[:, sl] = blk
        scales[:, b] = s_stored.squeeze(-1)
    return codes, scales


def q2_reconstruct(codes: torch.Tensor, scales: torch.Tensor) -> torch.Tensor:
    levels = unpack_q2_fp16_bitcast(codes).to(torch.float32)
    return levels * scales.to(torch.float32).repeat_interleave(128, dim=1)


def q2_output_mse(weight: torch.Tensor, codes: torch.Tensor, scales: torch.Tensor,
                  X: torch.Tensor, rotated: bool) -> float:
    """Output-space MSE mean ||X W^T - X_eff Wq^T||^2 (X_eff = X H_128 if rotated)."""
    wq = q2_reconstruct(codes, scales)
    Xf = X.to(torch.float32)
    y_true = Xf @ weight.to(torch.float32).transpose(0, 1)
    Xe = rotate_blocks(Xf, hadamard_128()) if rotated else Xf
    y_q = Xe @ wq.transpose(0, 1)
    return float((y_true - y_q).pow(2).mean())


class Q2TuringLinear(nn.Module):
    """Inference-only T1 Q2 linear: online H_128 activation rotation + dequant matmul.

    Reference (non-Triton) path for the optional Q2 arm; the packed striped Q2 Triton
    kernel is gated behind the local 3080 BN=128 + G3 fix (SOP-27 section 1.2).
    """

    def __init__(self, codes: torch.Tensor, scales: torch.Tensor):
        super().__init__()
        require(codes.dim() == 2 and codes.shape[1] % 128 == 0
                and scales.shape == (codes.shape[0], codes.shape[1] // 128),
                "Q2TuringLinear: geometry mismatch")
        self.register_buffer("codes", codes)
        self.register_buffer("scales", scales)
        self.register_buffer("H", hadamard_128().to(codes.device))
        self.in_features = codes.shape[1]
        self.out_features = codes.shape[0]

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        xr = rotate_blocks(x, self.H)
        wq = q2_reconstruct(self.codes, self.scales).to(x.dtype)
        return xr @ wq.transpose(0, 1)


def build_q2_banks(model: nn.Module, islands: Sequence[int],
                   hessians: Optional[dict] = None) -> dict:
    """Frozen-weight Q2 bank build for non-island layers; islands stay W4 (P0 #3/#4).

    Reads detached clones only; the source model is never mutated.
    """
    banks = {}
    island_set = set(int(i) for i in islands)
    for name, module in model.named_modules():
        if not isinstance(module, nn.Linear) or "lm_head" in name:
            continue
        if module.in_features % 128 != 0:
            continue
        layer_id = None
        parts = name.split(".")
        if "layers" in parts:
            layer_id = int(parts[parts.index("layers") + 1])
        if layer_id is None or layer_id in island_set:
            continue
        w = module.weight.detach().to(torch.float32).clone()
        h = None if hessians is None else hessians.get(name)
        banks[name] = quantize_q2_turing(w, h)
    return banks


def select_q2_islands(unary: Sequence[float], pairwise: dict, k: int,
                      pinned: Sequence[int] = (0,), screen_top: int = 12,
                      scale: int = 10 ** 6) -> dict:
    """O(L) W4-restore-in-Q2 screen (pin L0) + top-12 candidates + exact QPBO.

    unary[l]  = measured KL restore gain of keeping layer l in W4 (O(L) passes).
    pairwise  = {(i,j) i<j: I(i,j)} epistasis on the candidate set (<= 66 pairs).
    Objective (SOP-27 section 2.2): min sum (lam - eff_i) x_i + sum I_ij x_i x_j
    s.t. sum x_i <= k, eff_i = u_i + sum_{j != i} I_ij. Solved exactly by the
    embedded Opus 5.6 gap-certified QPBO knapsack solver.
    """
    L = len(unary)
    require(1 <= k <= L and len(pinned) <= k, "islands: bad k/pinned")
    require(all(0 <= p < L for p in pinned), "islands: pinned layer out of range")
    require(all(math.isfinite(u) for u in unary), "islands: non-finite unary")
    top = sorted(range(L), key=lambda i: (-unary[i], i))[:screen_top]
    cand = sorted(set(int(p) for p in pinned) | set(top))
    eff = {i: unary[i] + sum(pairwise.get((min(i, j), max(i, j)), 0.0)
                             for j in cand if j != i) for i in cand}
    effs = sorted(eff.values(), reverse=True)
    lam = effs[k] if k < len(effs) else effs[-1] - 1.0
    free = [i for i in cand if i not in pinned]
    budget = k - len(pinned)
    if budget == 0 or not free:
        return {"islands": sorted(int(p) for p in pinned), "lambda": lam,
                "candidates": cand, "value": 0, "gap": 0}
    c = [int(round((lam - eff[i]) * scale))
         + sum(int(round(pairwise.get((min(p, i), max(p, i)), 0.0) * scale))
               for p in pinned) for i in free]
    edges = {}
    for a in range(len(free)):
        for b in range(a + 1, len(free)):
            w = int(round(pairwise.get((free[a], free[b]), 0.0) * scale))
            if w != 0:
                edges[(a, b)] = w
    inst = qpbo.Instance(c, edges, [1] * len(free), budget)
    res = qpbo.solve(inst)
    islands = sorted([int(p) for p in pinned]
                     + [free[i] for i, x in enumerate(res["x"]) if x])
    require(len(islands) <= k, "islands: budget violated")
    return {"islands": islands, "lambda": lam, "candidates": cand,
            "value": res["value"], "gap": res["gap"]}


# ---------------------------------------------------------------------------
# T2b Good-Turing OOV calibration + 16K draft vocab
# ---------------------------------------------------------------------------

def good_turing_p0(counts: Sequence[int]) -> float:
    """P_0 = N_1 / N: unseen-token mass from singleton count over sample size."""
    n = sum(int(c) for c in counts)
    require(n >= 0 and all(c >= 0 for c in counts), "gt[p0]: negative counts")
    if n == 0:
        return 0.0
    n1 = sum(1 for c in counts if c == 1)
    return n1 / n


def build_draft_vocab(counts: torch.Tensor, size: int) -> torch.Tensor:
    """Frequency-pruned draft vocab: draft id -> target id (stable, deterministic)."""
    require(counts.dim() == 1 and 1 <= size <= counts.shape[0],
            "draft_vocab: bad counts/size")
    return torch.argsort(counts, descending=True, stable=True)[:size].contiguous()


# ---------------------------------------------------------------------------
# STE W4 linear (DRAFTER QAT TRAINING ONLY — never in timed benchmark loops)
# ---------------------------------------------------------------------------

class W4Linear(nn.Module):
    def __init__(self, in_features: int, out_features: int, group: int = 128):
        super().__init__()
        require(in_features % group == 0,
                f"w4linear[init]: in_features={in_features} not divisible by group={group}")
        self.in_features = in_features
        self.out_features = out_features
        self.group = group
        self.weight = nn.Parameter(torch.empty(out_features, in_features))
        nn.init.xavier_uniform_(self.weight)
        self._frozen_wq: Optional[torch.Tensor] = None
        self._frozen_triton: Optional[nn.Module] = None

    def quantized_weight(self) -> torch.Tensor:
        codes, scales = quantize_w4_g128(self.weight, self.group)
        return dequantize_w4(codes, scales)

    def freeze_w4(self, use_triton: bool = True) -> None:
        """Freeze trained weights for inference (packed Triton W4 on CUDA, cached wq on CPU)."""
        with torch.no_grad():
            codes, scales = quantize_w4_g128(self.weight.detach(), self.group)
            if (use_triton and self.weight.is_cuda and self.group == 128
                    and self.in_features % 128 == 0 and self.out_features % 128 == 0):
                import triton_w4_h200 as tw4
                words = pack_w4_uint32(codes)
                ws, sc = tw4.striped_pack(words, scales.transpose(0, 1).contiguous())
                self._frozen_triton = tw4.TritonW4Linear(
                    ws.to(self.weight.device), sc.to(self.weight.device))
                self._frozen_wq = None
            else:
                self._frozen_wq = dequantize_w4(codes, scales).to(self.weight.dtype)
                self._frozen_triton = None

    def unfreeze_w4(self) -> None:
        self._frozen_wq = None
        self._frozen_triton = None

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        if self._frozen_triton is not None:
            return self._frozen_triton(x)
        if self._frozen_wq is not None:
            return Fn.linear(x, self._frozen_wq.to(device=x.device, dtype=x.dtype))
        wq = self.quantized_weight()
        w = self.weight + (wq - self.weight).detach()          # straight-through
        return Fn.linear(x, w)


# ---------------------------------------------------------------------------
# 1-layer quantized-manifold-locked tree drafter
# ---------------------------------------------------------------------------

class ManifoldTreeDrafter(nn.Module):
    """EAGLE-3-class feature fusion + 1 W4 transformer block + pruned W4 draft head.

    taps: RMS-normalized hidden states of the FROZEN target (quantized taps for
    draft_q, BF16 taps for draft_f). draft_vocab_size: 16384 (frequency-pruned)
    or full target vocab. vocab_map maps draft IDs -> target IDs.
    """

    def __init__(self, hidden: int, embedding: nn.Embedding, draft_vocab_size: int,
                 vocab_map: Optional[torch.Tensor] = None, n_taps: int = 3,
                 inter: Optional[int] = None, n_heads: int = 4, group: int = 128):
        super().__init__()
        inter = inter if inter is not None else 2 * hidden
        require(hidden % n_heads == 0, "drafter[init]: hidden not divisible by n_heads")
        require(inter % group == 0 and hidden % group == 0 and (n_taps * hidden) % group == 0
                and (3 * hidden) % group == 0,
                "drafter[init]: dims incompatible with quant group")
        self.hidden = hidden
        self.n_taps = n_taps
        self.n_heads = n_heads
        self.draft_vocab_size = draft_vocab_size
        self.target_vocab_size = embedding.num_embeddings
        require(draft_vocab_size <= self.target_vocab_size,
                "drafter[init]: draft vocab larger than target vocab")
        if vocab_map is None:
            vocab_map = torch.arange(draft_vocab_size, dtype=torch.long)
        require(vocab_map.shape == (draft_vocab_size,),
                "drafter[init]: vocab_map shape mismatch")
        require(bool(((vocab_map >= 0) & (vocab_map < self.target_vocab_size)).all()),
                "drafter[init]: vocab_map ID out of target range")
        self.register_buffer("vocab_map", vocab_map.clone())
        self.embedding = embedding
        for p in self.embedding.parameters():
            p.requires_grad_(False)
        self.fuse = W4Linear(n_taps * hidden, hidden, group)
        self.qkv = W4Linear(hidden, 3 * hidden, group)
        self.o = W4Linear(hidden, hidden, group)
        self.gate_up = W4Linear(hidden, 2 * inter, group)
        self.down = W4Linear(inter, hidden, group)
        self.head = W4Linear(hidden, draft_vocab_size, group)
        self.inter = inter

    def forward(self, taps: torch.Tensor, next_tokens: torch.Tensor,
                return_hidden: bool = False):
        """taps [B,T,n_taps*h], next_tokens [B,T] -> draft logits [B,T,draft_vocab]."""
        require(taps.dim() == 3 and taps.shape[-1] == self.n_taps * self.hidden,
                "drafter[forward]: taps shape mismatch")
        require(next_tokens.shape == taps.shape[:2],
                "drafter[forward]: next_tokens shape mismatch")
        b, t, _ = taps.shape
        x = self.fuse(taps) + self.embedding(next_tokens)
        h = rms(x)
        q, k, v = self.qkv(h).chunk(3, dim=-1)
        shape = (b, t, self.n_heads, self.hidden // self.n_heads)
        q, k, v = (z.reshape(shape).transpose(1, 2) for z in (q, k, v))
        att = Fn.scaled_dot_product_attention(q, k, v, is_causal=True)
        att = att.transpose(1, 2).reshape(b, t, self.hidden)
        x = x + self.o(att)
        gu = self.gate_up(rms(x))
        g, u = gu.chunk(2, dim=-1)
        x = x + self.down(Fn.silu(g) * u)
        h_final = rms(x)
        logits = self.head(h_final)
        if return_hidden:
            return logits, h_final
        return logits

    def freeze_w4(self, use_triton: bool = True) -> None:
        """Freeze all 6 W4Linear layers for zero-STE inference (packed Triton on CUDA)."""
        for lin in (self.fuse, self.qkv, self.o, self.gate_up, self.down, self.head):
            lin.freeze_w4(use_triton=use_triton)

    def unfreeze_w4(self) -> None:
        for lin in (self.fuse, self.qkv, self.o, self.gate_up, self.down, self.head):
            lin.unfreeze_w4()

    def _step_kv(self, tap_step: torch.Tensor, tok_step: torch.Tensor,
                 kv_cache: Optional[tuple] = None) -> tuple:
        """Causal prefill or 1-token decode step through the 1-layer drafter with KV cache."""
        b, t, _ = tap_step.shape
        x = self.fuse(tap_step) + self.embedding(tok_step)
        h = rms(x)
        q, k_new, v_new = self.qkv(h).chunk(3, dim=-1)
        shape = (b, t, self.n_heads, self.hidden // self.n_heads)
        q, k_new, v_new = (z.reshape(shape).transpose(1, 2) for z in (q, k_new, v_new))
        if kv_cache is None:
            k_all, v_all = k_new, v_new
            att = Fn.scaled_dot_product_attention(q, k_all, v_all, is_causal=(t > 1))
        else:
            k_all = torch.cat([kv_cache[0], k_new], dim=2)
            v_all = torch.cat([kv_cache[1], v_new], dim=2)
            att = Fn.scaled_dot_product_attention(q, k_all, v_all, is_causal=False)
        att = att.transpose(1, 2).reshape(b, t, self.hidden)
        x = x + self.o(att)
        gu = self.gate_up(rms(x))
        g, u = gu.chunk(2, dim=-1)
        x = x + self.down(Fn.silu(g) * u)
        h_final = rms(x)
        return h_final, (k_all, v_all)

    def to_target_ids(self, draft_ids: torch.Tensor) -> torch.Tensor:
        return self.vocab_map[draft_ids]

    def chain_draft(self, taps: torch.Tensor, ids: Sequence[int], k: int) -> list:
        """Real KV-cached autoregressive k-chain draft (no oracle, 0 extra target passes).

        Consumes ONLY the verified prefix's cached target taps (length len(ids)-1;
        accepts length len(ids) for backward compatibility by slicing taps[:len(ids)-1]
        without peeking at taps[-1]). Step 0 runs causal prefill with head on the last
        position only; steps 1..k-1 run 1-token KV-cached EAGLE recurrence.
        """
        require(k >= 1 and len(ids) >= 2 and taps.shape[0] in (len(ids) - 1, len(ids)),
                "drafter[chain]: need >= 2 ids and matching cached taps")
        taps = taps[:len(ids) - 1].to(device=self.fuse.weight.device,
                                      dtype=self.fuse.weight.dtype)
        device = taps.device
        seq_taps = taps.unsqueeze(0)
        seq_toks = torch.tensor([list(ids[1:])], dtype=torch.long, device=device)
        drafts: list = []
        with torch.no_grad():
            hid, kv = self._step_kv(seq_taps, seq_toks, None)
            for j in range(k):
                logits = self.head(hid[:, -1:])
                d = int(logits[0, -1].argmax())
                tid = int(self.vocab_map[d])
                drafts.append(tid)
                if j + 1 == k:
                    break
                nxt_tap = rms(hid[0, -1]).repeat(self.n_taps).view(1, 1, -1)
                nxt_tok = torch.tensor([[tid]], dtype=torch.long, device=device)
                hid, kv = self._step_kv(nxt_tap, nxt_tok, kv)
        return drafts


def manifold_distill_loss(draft_logits: torch.Tensor, teacher_logits: torch.Tensor,
                          vocab_map: torch.Tensor, temperature: float = 1.0) -> torch.Tensor:
    """KL(p_target_restricted || q_draft) + 0.3 CE(argmax p_restricted, q_draft)."""
    require(draft_logits.dim() == 2 and teacher_logits.dim() == 2,
            "drafter[loss]: expected 2-D logits")
    require(draft_logits.shape[0] == teacher_logits.shape[0],
            "drafter[loss]: position count mismatch")
    require(temperature > 0.0, "drafter[loss]: temperature must be > 0")
    t_restricted = teacher_logits[:, vocab_map] / temperature
    log_p = Fn.log_softmax(t_restricted, dim=-1)
    log_q = Fn.log_softmax(draft_logits / temperature, dim=-1)
    kl = (log_p.exp() * (log_p - log_q)).sum(dim=-1).mean()
    hard = t_restricted.argmax(dim=-1)
    ce = Fn.cross_entropy(draft_logits, hard)
    return kl + 0.3 * ce


def distill_step(drafter: ManifoldTreeDrafter, taps: torch.Tensor,
                 next_tokens: torch.Tensor, teacher_logits: torch.Tensor,
                 optimizer: torch.optim.Optimizer, temperature: float = 1.0) -> float:
    optimizer.zero_grad(set_to_none=True)
    logits = drafter(taps, next_tokens)
    loss = manifold_distill_loss(logits.reshape(-1, logits.shape[-1]),
                                 teacher_logits.reshape(-1, teacher_logits.shape[-1]),
                                 drafter.vocab_map, temperature)
    loss.backward()
    torch.nn.utils.clip_grad_norm_(drafter.parameters(), 1.0)
    optimizer.step()
    return float(loss.detach().item())


# ---------------------------------------------------------------------------
# Exact 2x2 counterfactual Delta_lock evaluator
# ---------------------------------------------------------------------------

def measure_tau(target_next: Callable, propose_ctx: Callable, prefix: Sequence[int],
                n_cycles: int, k: int) -> float:
    """Mean accepted tokens/cycle (incl. bonus) for depth-k chain speculation.

    propose_ctx(full_ctx_tuple) drafts one token; verification is sequential greedy
    (equivalent to one batched verify pass under target row-batch invariance).
    """
    require(n_cycles >= 1 and k >= 0, "tau[measure]: n_cycles >= 1 and k >= 0 required")
    committed = list(prefix)
    x = int(target_next(tuple(committed)))
    total = 0
    for _ in range(n_cycles):
        drafts = []
        ctx = tuple(committed) + (x,)
        for _ in range(k):
            d = int(propose_ctx(ctx))
            drafts.append(d)
            ctx = ctx + (d,)
        accepted = 0
        for j, d in enumerate(drafts):
            y = int(target_next(tuple(committed) + (x,) + tuple(drafts[:j])))
            if y != d:
                break
            accepted += 1
        verified = [x] + drafts[:accepted]
        bonus = int(target_next(tuple(committed) + tuple(verified)))
        total += accepted + 1                      # accepted drafts + bonus (x already emitted)
        committed.extend(verified)
        x = bonus
    return total / n_cycles


def delta_lock_2x2(tau_qq: float, tau_fq: float, tau_qf: float, tau_ff: float,
                   bar: float = 0.25) -> dict:
    """Feature-source x inference-target crossover on MEASURED taus only.

    tau_qq: quant-manifold-trained draft on quant target; tau_fq: BF16-manifold-trained
    draft on quant target (the EAGLE-3-as-published null); *_qf / *_ff on BF16 target.
    Delta_lock = tau_qq - tau_fq must be >= bar (+0.25 tok/cycle) to certify the lock.
    """
    for name, val in (("tau_qq", tau_qq), ("tau_fq", tau_fq),
                      ("tau_qf", tau_qf), ("tau_ff", tau_ff)):
        require(math.isfinite(val) and val >= 1.0,
                f"delta_lock[{name}]: {val!r} must be finite and >= 1.0")
    delta = tau_qq - tau_fq
    interaction = (tau_qq - tau_fq) - (tau_qf - tau_ff)
    return {"delta_lock": delta, "interaction": interaction, "bar": bar,
            "pass": delta >= bar,
            "matrix": {"quant_draft": {"quant_target": tau_qq, "fp16_target": tau_qf},
                       "fp16_draft": {"quant_target": tau_fq, "fp16_target": tau_ff}}}


# ---------------------------------------------------------------------------
# astra-w6u stopping: Opus 5.6 corrected denominator T_k = V(M_k) + k*c (P0 #5)
# ---------------------------------------------------------------------------

def _validate_costs(t_draft: float, t_ver: float, delta_t_ver: float) -> None:
    require(math.isfinite(t_draft) and t_draft > 0.0,
            f"w6u[cost]: T_draft={t_draft!r} must be finite > 0")
    require(math.isfinite(t_ver) and t_ver > 0.0,
            f"w6u[cost]: T_ver={t_ver!r} must be finite > 0")
    require(math.isfinite(delta_t_ver) and delta_t_ver >= 0.0,
            f"w6u[cost]: Delta_T_ver={delta_t_ver!r} must be finite >= 0")


def _validate_probs(accept_probs: Sequence[float]) -> None:
    require(len(accept_probs) >= 1, "w6u[probs]: empty acceptance profile")
    for a in accept_probs:
        require(math.isfinite(a) and 0.0 <= a <= 1.0,
                f"w6u[probs]: acceptance {a!r} outside [0, 1]")


def expected_tokens_at(accept_probs: Sequence[float], k: int) -> float:
    """E[L]_k = 1 + sum_{j=1..k} prod_{i=1..j} a_i  (bonus token included)."""
    _validate_probs(accept_probs)
    require(0 <= k <= len(accept_probs), "w6u[E]: k outside profile depth")
    e, prod = 1.0, 1.0
    for j in range(k):
        prod *= accept_probs[j]
        e += prod
    return e


def marginal_gain_at(accept_probs: Sequence[float], k: int) -> float:
    """Delta_E_{k+1} = prod_{i=1..k+1} a_i."""
    _validate_probs(accept_probs)
    require(0 <= k < len(accept_probs), "w6u[dE]: k outside profile depth")
    prod = 1.0
    for i in range(k + 1):
        prod *= accept_probs[i]
    return prod


def cycle_time(k: int, t_draft: float, t_ver: float, delta_t_ver: float = 0.0) -> float:
    """T_k = V(M_k) + k*c with c = t_draft + delta_t_ver (verification cost accrued)."""
    _validate_costs(t_draft, t_ver, delta_t_ver)
    return t_ver + k * (t_draft + delta_t_ver)


def throughput_at(accept_probs: Sequence[float], k: int, t_draft: float,
                  t_ver: float, delta_t_ver: float = 0.0) -> float:
    return expected_tokens_at(accept_probs, k) / cycle_time(k, t_draft, t_ver, delta_t_ver)


def stopping_certificate(accept_probs: Sequence[float], k: int, t_draft: float,
                         t_ver: float, delta_t_ver: float = 0.0) -> dict:
    """Exact corrected astra-w6u inequality at depth k (stop iff holds).

    Denominator is the FULL accrued cycle time T_k = t_ver + k*(t_draft + delta_t_ver)
    (Opus 5.6 Problem 3 correction; the literal t_ver + k*t_draft stops too early).
    """
    _validate_probs(accept_probs)
    _validate_costs(t_draft, t_ver, delta_t_ver)
    require(0 <= k < len(accept_probs), "w6u[cert]: k outside profile depth")
    de = marginal_gain_at(accept_probs, k)
    e = expected_tokens_at(accept_probs, k)
    threshold = e * (t_draft + delta_t_ver) / cycle_time(k, t_draft, t_ver, delta_t_ver)
    return {"k": k, "delta_E": de, "E_L": e, "threshold": threshold, "stop": de <= threshold}


def w6u_best_depth(accept_probs: Sequence[float], t_draft: float, t_ver: float,
                   delta_t_ver: float = 0.0, max_depth: Optional[int] = None) -> int:
    """Exact marginal-gain stopping; O(max_depth) scalars, no allocations.

    With the corrected denominator this equals the global argmax of
    E[L]_k / (t_ver + k*(t_draft + delta_t_ver)) for EVERY chain profile and every
    delta_t_ver >= 0 (Opus 5.6: gain/cost nonincreasing on chains with constant steps).
    """
    _validate_probs(accept_probs)
    _validate_costs(t_draft, t_ver, delta_t_ver)
    depth = len(accept_probs) if max_depth is None else max_depth
    require(0 <= depth <= len(accept_probs), "w6u[depth]: max_depth outside profile")
    k = 0
    e = 1.0
    prod = 1.0
    c = t_draft + delta_t_ver
    while k < depth:
        prod *= accept_probs[k]
        threshold = e * c / (t_ver + k * c)
        if prod <= threshold:
            break
        e += prod
        k += 1
    return k


def exhaustive_best_depth(accept_probs: Sequence[float], t_draft: float, t_ver: float,
                          delta_t_ver: float = 0.0, max_depth: Optional[int] = None) -> int:
    """Independent global argmax of throughput (tie -> smaller depth). Cross-check only."""
    _validate_probs(accept_probs)
    _validate_costs(t_draft, t_ver, delta_t_ver)
    depth = len(accept_probs) if max_depth is None else max_depth
    require(0 <= depth <= len(accept_probs), "w6u[exhaustive]: max_depth outside profile")
    best_k, best_r = 0, throughput_at(accept_probs, 0, t_draft, t_ver, delta_t_ver)
    for k in range(1, depth + 1):
        r = throughput_at(accept_probs, k, t_draft, t_ver, delta_t_ver)
        if r > best_r:
            best_k, best_r = k, r
    return best_k


def adaptive_vs_static(accept_probs: Sequence[float], static_k: int, t_draft: float,
                       t_ver: float, delta_t_ver: float = 0.0) -> dict:
    """Throughput of the w6u adaptive depth vs a static K on one acceptance profile."""
    _validate_probs(accept_probs)
    require(0 <= static_k <= len(accept_probs), "w6u[static]: static_k outside profile")
    k_adapt = w6u_best_depth(accept_probs, t_draft, t_ver, delta_t_ver)
    r_adapt = throughput_at(accept_probs, k_adapt, t_draft, t_ver, delta_t_ver)
    r_static = throughput_at(accept_probs, static_k, t_draft, t_ver, delta_t_ver)
    return {"adaptive_k": k_adapt, "static_k": static_k,
            "adaptive_throughput": r_adapt, "static_throughput": r_static,
            "gain": r_adapt / r_static - 1.0}


# ---------------------------------------------------------------------------
# Opus 5.6 global common-threshold lambda* (exact Dinkelbach over profile types)
# ---------------------------------------------------------------------------

def _stopping_types(profiles: Sequence[Sequence[float]], weights: Sequence[float],
                    t_draft: float, t_ver: float, delta_t_ver: float) -> list:
    require(len(profiles) == len(weights) and len(profiles) >= 1,
            "lambda*: profiles/weights length mismatch")
    require(all(w > 0.0 for w in weights), "lambda*: weights must be > 0")
    types = []
    for w, prof in zip(weights, profiles):
        _validate_probs(prof)
        E = [Fraction(expected_tokens_at(prof, k)) for k in range(len(prof) + 1)]
        T = [Fraction(cycle_time(k, t_draft, t_ver, delta_t_ver))
             for k in range(len(prof) + 1)]
        types.append((Fraction(w), E, T))
    return types


def lambda_star_stopping(profiles: Sequence[Sequence[float]], weights: Sequence[float],
                         t_draft: float, t_ver: float,
                         delta_t_ver: float = 0.0) -> tuple:
    """Exact global common-threshold lambda* and per-type depths (Dinkelbach)."""
    types = _stopping_types(profiles, weights, t_draft, t_ver, delta_t_ver)
    lam, ks = wts.adaptive_optimum(types)
    return float(lam), list(ks)


def stopping_bakeoff(profiles: Sequence[Sequence[float]], weights: Sequence[float],
                     t_draft: float, t_ver: float, delta_t_ver: float = 0.0) -> dict:
    """Global lambda* vs per-profile ratio rule vs best static depth K (exact Fractions)."""
    types = _stopping_types(profiles, weights, t_draft, t_ver, delta_t_ver)
    lam, ks = wts.adaptive_optimum(types)
    thr_global = wts.throughput(types, ks)
    own = [w6u_best_depth(p, t_draft, t_ver, delta_t_ver) for p in profiles]
    thr_own = wts.throughput(types, own)
    thr_static, static_k = wts.static_optimum(types)
    require(thr_global >= thr_own and thr_global >= thr_static,
            "lambda*: global optimum dominated (solver fault)")
    return {"lambda_star": float(lam), "global_depths": list(ks),
            "per_profile_depths": own, "static_k": int(static_k),
            "thr_global": float(thr_global), "thr_per_profile": float(thr_own),
            "thr_static": float(thr_static),
            "gain_global_vs_per_profile": float(thr_global / thr_own - 1),
            "gain_global_vs_static": float(thr_global / thr_static - 1)}
