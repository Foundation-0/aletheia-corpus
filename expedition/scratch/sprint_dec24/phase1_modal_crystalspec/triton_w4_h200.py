"""Real packed-uint32 W4A16_g128 striped Triton GEMV/GEMM for H200 (CrystalSpec Stage-1).

Ported from the battle-tested V5 striped kernel (phase0b_v2_q2_striped/kernels_v5.py,
177.8 GB/s at B=1 on sm_86) with the Phase-0 T1 fixes:
  * BN=128 coalesced GEMV (16 uint32 = 64 B per row -> 100% 32-B sector efficiency),
  * G6 non-power-of-2 split_K chosen by Opus 5.6's EXACT Diophantine wave scheduler
    (upper Farey / intermediate convergents, P=132 H200 SMs, alpha=1/50 launch tax),
    never the old pow2 heuristic.

Weight banks are built from FROZEN weights (read-only .detach().clone()); the source
model is never mutated in place (P0 #3). A pure-PyTorch CPU reference path
(reference_linear / unpack_striped) backs the R4 CPU suite; Triton kernels are
compiled lazily on first CUDA call only.

R4: zero bare asserts; explicit RuntimeError on every violation.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache

import torch
from torch import nn

from preflight_gate import require
import diophantine_wave_scheduler as wave
import w4_manifold_drafter as w4m

H200_SMS = 132
SPLIT_MAX = 32
LAUNCH_ALPHA = Fraction(1, 50)
BN_GEMV = 128
BN_GEMM = 128

# Qwen3-4B: d=2560, Q=4096, KV=2048 (fused QKV out 6144), ff=9728, L=36.
QWEN3_4B_PROJECTIONS = {
    "qkv": (2560, 6144),
    "o": (4096, 2560),
    "gate_up": (2560, 19456),
    "down": (9728, 2560),
}


@lru_cache(maxsize=256)
def g6_split_k(n_tiles: int, P: int = H200_SMS, alpha=LAUNCH_ALPHA,
               S: int = SPLIT_MAX) -> int:
    """Exact optimal non-pow2 split factor via the embedded Opus 5.6 solver (cached)."""
    require(isinstance(n_tiles, int) and n_tiles >= 1, "g6: n_tiles must be >= 1")
    require(isinstance(P, int) and P >= 1 and S >= 1, "g6: bad P/S")
    return int(wave.optimal_split(n_tiles, P, S, Fraction(alpha)))


def qwen3_4b_split_table(alpha=LAUNCH_ALPHA) -> dict:
    """Exact G6 split table for every Qwen3-4B projection at B=1 (BN=128 tiles)."""
    table = {}
    for name, (k, n) in QWEN3_4B_PROJECTIONS.items():
        require(k % 128 == 0 and n % BN_GEMV == 0, f"g6[table]: {name} geometry")
        tiles = n // BN_GEMV
        s = g6_split_k(tiles, alpha=alpha)
        t = int(wave.best_power_of_two(tiles, H200_SMS, SPLIT_MAX, Fraction(alpha)))
        cs = wave.cost(tiles, s, H200_SMS, Fraction(alpha))
        ct = wave.cost(tiles, t, H200_SMS, Fraction(alpha))
        table[name] = {"K": k, "N": n, "tiles": tiles, "split_k": s,
                       "waves": int(wave.waves(tiles, s, H200_SMS)),
                       "efficiency": float(wave.efficiency(tiles, s, H200_SMS)),
                       "pow2_split": t, "cost_gain_vs_pow2": float(ct / cs)}
    return table


# ---------------------------------------------------------------------------
# Striped packing (exact V5 layout) + pure-torch inverse + CPU reference path
# ---------------------------------------------------------------------------

def striped_pack(words: torch.Tensor, scales: torch.Tensor) -> tuple:
    """V5 striped relayout: each uint32 word spans the 8 stripes of a 128-col tile.

    words [K, N//8] (uint32 or int32 bit patterns from w4m.pack_w4_uint32),
    scales [K//128, N]. Returns (w_striped uint32 [K, N//8], scales).
    """
    w = words.view(torch.uint32) if words.dtype == torch.int32 else words
    require(w.dtype == torch.uint32 and w.dim() == 2, "striped[pack]: uint32 [K,N//8]")
    d, nw = w.shape
    n = nw * 8
    require(n % BN_GEMV == 0 and scales.shape == (d // 128, n),
            "striped[pack]: geometry mismatch")
    raw = w.view(torch.uint8).view(d, -1, 64)
    q = torch.stack((raw & 15, raw >> 4), -1).view(d, -1, 8, 16)
    t = q.transpose(-1, -2).reshape(d, n // 2, 2)
    return (t[:, :, 0] | (t[:, :, 1] << 4)).contiguous().view(torch.uint32), scales


def unpack_striped(w_striped: torch.Tensor, n: int) -> torch.Tensor:
    """Exact inverse of striped_pack -> codes [N, K] in [-7, 7] (CPU reference).

    Striped word wi, nibble j holds output column (wi//16)*128 + 16*j + wi%16
    (the _gemv lane mapping: col = pid*128 + arange(16), word = pid*16 + arange(16)).
    """
    require(w_striped.dtype == torch.uint32 and w_striped.dim() == 2
            and w_striped.shape[1] == n // 8 and n % BN_GEMV == 0,
            "striped[unpack]: geometry mismatch")
    w = w_striped.to(torch.int64)
    k = w.shape[0]
    wi = torch.arange(n // 8, device=w.device)
    base = (wi // 16) * BN_GEMV + (wi % 16)
    cols = torch.empty(k, n, dtype=torch.int64, device=w.device)
    for j in range(8):
        cols[:, base + 16 * j] = (w >> (4 * j)) & 15
    return (cols - w4m.W4_LEVELS).transpose(0, 1).to(torch.int8)


def reference_linear(x: torch.Tensor, w_striped: torch.Tensor,
                     scales: torch.Tensor) -> torch.Tensor:
    """Pure-PyTorch CPU reference: unpack -> dequant -> FP32 matmul (R4 path)."""
    n = scales.shape[1]
    codes = unpack_striped(w_striped, n)
    wq = w4m.dequantize_w4(codes, scales.transpose(0, 1).contiguous())
    return (x.to(torch.float32) @ wq.transpose(0, 1)).to(x.dtype)


def build_w4_op(weight: torch.Tensor, group: int = 128,
                hessian: torch.Tensor | None = None) -> tuple:
    """Frozen weight [N, K] -> (w_striped uint32 [K, N//8], scales fp16 [K//g, N]).

    Reads weight.detach() only; NEVER writes to the source tensor (P0 #3).
    When hessian is provided:
      - 3-D (K//group, group, group): zero-decode-tax Act-Order Block-128 Cholesky-GPTQ.
      - 1-D (K,) or 2-D (N, K): activation-weighted clip search + closed-form LS scales.
    """
    require(weight.dim() == 2, "w4op: weight must be [N, K]")
    n, k = weight.shape
    require(k % group == 0 and n % BN_GEMV == 0,
            f"w4op: N={n} must be %128 and K={k} must be %{group}")
    if hessian is not None and hessian.dim() == 3:
        codes, scales = w4m.quantize_w4_gptq(weight.detach(), hessian, group=group)
    else:
        codes, scales = w4m.quantize_w4_g128(weight.detach(), group, hessian_diag=hessian)
    words = w4m.pack_w4_uint32(codes)
    return striped_pack(words, scales.transpose(0, 1).contiguous())


# ---------------------------------------------------------------------------
# Triton kernels (lazy compile; dense port of kernels_v5, G6 split_K)
# ---------------------------------------------------------------------------

_KERNELS = None


def _kernels():
    global _KERNELS
    if _KERNELS is not None:
        return _KERNELS
    import triton
    import triton.language as tl

    @triton.jit
    def _gemv(X, W, S, Part, D: tl.constexpr, N: tl.constexpr, SPLIT: tl.constexpr):
        split = tl.program_id(1)
        col = tl.program_id(0) * 128 + tl.arange(0, 16)
        word = tl.program_id(0) * 16 + tl.arange(0, 16)
        acc0 = tl.full((16, 16), 0., tl.float32)
        acc1 = tl.full((16, 16), 0., tl.float32)
        acc2 = tl.full((16, 16), 0., tl.float32)
        acc3 = tl.full((16, 16), 0., tl.float32)
        acc4 = tl.full((16, 16), 0., tl.float32)
        acc5 = tl.full((16, 16), 0., tl.float32)
        acc6 = tl.full((16, 16), 0., tl.float32)
        acc7 = tl.full((16, 16), 0., tl.float32)
        for start in range(split * 16, D, 16 * SPLIT):
            k = start + tl.arange(0, 16)
            a = tl.load(X + k).to(tl.float32)
            ptr = S + (start // 128) * N + col[None, :]
            w = tl.load(W + k[:, None] * (N // 8) + word[None, :])
            bits0 = (((w >> 0) & 15) | 0x6400).to(tl.uint16)
            q0 = (bits0.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc0 += a[:, None] * (q0 * tl.load(ptr + 0)).to(tl.float32)
            bits1 = (((w >> 4) & 15) | 0x6400).to(tl.uint16)
            q1 = (bits1.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc1 += a[:, None] * (q1 * tl.load(ptr + 16)).to(tl.float32)
            bits2 = (((w >> 8) & 15) | 0x6400).to(tl.uint16)
            q2 = (bits2.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc2 += a[:, None] * (q2 * tl.load(ptr + 32)).to(tl.float32)
            bits3 = (((w >> 12) & 15) | 0x6400).to(tl.uint16)
            q3 = (bits3.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc3 += a[:, None] * (q3 * tl.load(ptr + 48)).to(tl.float32)
            bits4 = (((w >> 16) & 15) | 0x6400).to(tl.uint16)
            q4 = (bits4.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc4 += a[:, None] * (q4 * tl.load(ptr + 64)).to(tl.float32)
            bits5 = (((w >> 20) & 15) | 0x6400).to(tl.uint16)
            q5 = (bits5.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc5 += a[:, None] * (q5 * tl.load(ptr + 80)).to(tl.float32)
            bits6 = (((w >> 24) & 15) | 0x6400).to(tl.uint16)
            q6 = (bits6.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc6 += a[:, None] * (q6 * tl.load(ptr + 96)).to(tl.float32)
            bits7 = (((w >> 28) & 15) | 0x6400).to(tl.uint16)
            q7 = (bits7.to(tl.float16, bitcast=True) - 1031.).to(tl.float16)
            acc7 += a[:, None] * (q7 * tl.load(ptr + 112)).to(tl.float32)
        tl.store(Part + split * N + col + 0, tl.sum(acc0, 0))
        tl.store(Part + split * N + col + 16, tl.sum(acc1, 0))
        tl.store(Part + split * N + col + 32, tl.sum(acc2, 0))
        tl.store(Part + split * N + col + 48, tl.sum(acc3, 0))
        tl.store(Part + split * N + col + 64, tl.sum(acc4, 0))
        tl.store(Part + split * N + col + 80, tl.sum(acc5, 0))
        tl.store(Part + split * N + col + 96, tl.sum(acc6, 0))
        tl.store(Part + split * N + col + 112, tl.sum(acc7, 0))

    @triton.jit
    def _gemm(X, W, S, Part, D: tl.constexpr, N: tl.constexpr, B: tl.constexpr,
              BM: tl.constexpr, BN: tl.constexpr, BK: tl.constexpr,
              SPLIT: tl.constexpr):
        split = tl.program_id(1)
        col = tl.program_id(0) * BN + tl.arange(0, BN)
        word = tl.program_id(0) * (BN // 8) + tl.arange(0, BN // 8)
        m = tl.arange(0, BM)
        shifts = (tl.arange(0, 8) * 4).to(tl.uint32)
        acc = tl.full((BM, BN), 0., tl.float32)
        for start in range(split * BK, D, BK * SPLIT):
            k = start + tl.arange(0, BK)
            packed = tl.load(W + k[:, None] * (N // 8) + word[None, :])
            # Striped layout: word lane in 0..15, nibble j in 0..7 -> col 16*j + lane.
            code = (packed[:, None, :] >> shifts[None, :, None]) & 15
            code = tl.reshape(code, (BK, BN))
            q = ((code | 0x6400).to(tl.uint16).to(tl.float16, bitcast=True)
                 - 1031.).to(tl.float16)
            scale = tl.load(S + (start // 128) * N + col)[None, :]
            w = (q * scale).to(tl.float16)
            a = tl.load(X + m[:, None] * D + k[None, :], m[:, None] < B, 0.)
            acc = tl.dot(a, w, acc)
        tl.store(Part + (split * B + m[:, None]) * N + col[None, :], acc, m[:, None] < B)

    @triton.jit
    def _reduce(Part, Y, SIZE: tl.constexpr, SPLIT: tl.constexpr,
                SPLIT_POW2: tl.constexpr):
        i = tl.program_id(0) * 256 + tl.arange(0, 256)
        s = tl.arange(0, SPLIT_POW2)
        m = (s[:, None] < SPLIT) & (i[None, :] < SIZE)
        tl.store(Y + i,
                 tl.sum(tl.load(Part + s[:, None] * SIZE + i[None, :], m, 0.), 0),
                 i < SIZE)

    _KERNELS = (_gemv, _gemm, _reduce)
    return _KERNELS


def triton_linear(x: torch.Tensor, op: tuple, split: int | None = None) -> torch.Tensor:
    """Striped W4A16_g128 projection on CUDA with exact G6 split_K (P=132)."""
    w, s = op
    b, d = x.shape
    n = s.shape[1]
    require(x.is_cuda and w.is_cuda and s.is_cuda, "triton[w4]: CUDA tensors required")
    require(w.dtype == torch.uint32 and w.shape == (d, n // 8) and d % 128 == 0
            and n % BN_GEMV == 0 and s.shape == (d // 128, n)
            and x.dtype == torch.float16 and s.dtype == torch.float16
            and x.is_contiguous() and 1 <= b <= 32,
            "triton[w4]: unsupported geometry/dtype")
    gemv, gemm, reduce = _kernels()
    if split is None:
        tiles = n // (BN_GEMV if b == 1 else BN_GEMM)
        split = g6_split_k(tiles)
    require(1 <= split <= SPLIT_MAX, "triton[w4]: split out of range")
    out = x.new_empty((b, n))
    part = out if split == 1 else x.new_empty((split, b, n), dtype=torch.float32)
    if b == 1:
        gemv[(n // BN_GEMV, split)](x, w, s, part, d, n, split,
                                    num_warps=2, num_stages=2)
    else:
        bm = 16 if b <= 16 else 32
        gemm[(n // BN_GEMM, split)](x, w, s, part, d, n, b, bm,
                                    BN_GEMM, 32, split, num_warps=4, num_stages=2)
    if split > 1:
        split_pow2 = 1 << (split - 1).bit_length()
        reduce[((b * n + 255) // 256,)](part, out, b * n, split, split_pow2,
                                        num_warps=2)
    return out


def verify_triton_parity(op: tuple, max_abs_tol: float = 0.05) -> dict:
    """Fast GPU numerical check: _gemv (b=1), odd _gemm (b=17), full _gemm (b=32)."""
    w, s = op
    d = w.shape[0]
    gen = torch.Generator(device=w.device)
    gen.manual_seed(0)
    errs = {}
    for b in (1, 17, 32):
        x = torch.randn((b, d), generator=gen, device=w.device,
                        dtype=torch.float16) * 0.25
        y_tri = triton_linear(x, op)
        y_ref = reference_linear(x, w, s)
        err = float((y_tri.float() - y_ref.float()).abs().max().item())
        require(err < max_abs_tol,
                f"verify_triton_parity: b={b} max_abs_err={err:.5f} >= {max_abs_tol}")
        errs[f"b{b}"] = round(err, 6)
    return errs


class TritonW4Linear(nn.Module):
    """Inference-only packed W4 linear (no STE, no fake quant in the hot path)."""

    def __init__(self, w_striped: torch.Tensor, scales: torch.Tensor,
                 bias: torch.Tensor | None = None):
        super().__init__()
        require(w_striped.dtype == torch.uint32 and scales.dtype == torch.float16,
                "TritonW4Linear: dtype mismatch")
        self.register_buffer("w", w_striped)
        self.register_buffer("scales", scales)
        if bias is not None:
            self.register_buffer("bias", bias.detach().clone())
        else:
            self.bias = None
        self.in_features = w_striped.shape[0]
        self.out_features = scales.shape[1]
        self.split = g6_split_k(self.out_features // BN_GEMV)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        shape = x.shape
        rows = x.reshape(-1, self.in_features)
        orig_dtype = rows.dtype
        rows = rows.to(torch.float16).contiguous()
        op = (self.w, self.scales)
        if rows.shape[0] <= 32:
            y = triton_linear(rows, op, split=self.split)
        else:
            chunks = [triton_linear(rows[s:s + 32], op, split=self.split)
                      for s in range(0, rows.shape[0], 32)]
            y = torch.cat(chunks, 0)
        y = y.reshape(*shape[:-1], self.out_features).to(orig_dtype)
        if self.bias is not None:
            y = y + self.bias.to(orig_dtype)
        return y


def build_w4_banks(model: nn.Module, group: int = 128,
                   exclude: tuple = ("lm_head",),
                   hessians: dict | None = None) -> dict:
    """Read-only sweep: frozen nn.Linear weights -> packed striped W4 banks.

    The tied E_0 / lm_head stays BF16 (Astra shared-E_0 single stream). The source
    model is NEVER mutated here (P0 #3): banks are built from detached clones.
    Optional hessians dict maps linear name -> block (nb, g, g) or diag (K,) tensor.
    """
    banks = {}
    for name, module in model.named_modules():
        if not isinstance(module, nn.Linear):
            continue
        if any(tag in name for tag in exclude):
            continue
        if module.in_features % group != 0 or module.out_features % BN_GEMV != 0:
            continue
        weight = module.weight.detach().to(torch.float32).clone()
        h = None if hessians is None else hessians.get(name)
        banks[name] = build_w4_op(weight, group, hessian=h)
    require(len(banks) > 0, "build_w4_banks: no eligible linear layers")
    return banks


def install_banks(model: nn.Module, banks: dict) -> int:
    """Replace nn.Linear children with TritonW4Linear built from prebuilt banks."""
    replaced = 0
    for name, module in list(model.named_modules()):
        for child_name, child in list(module.named_children()):
            full = f"{name}.{child_name}" if name else child_name
            if full not in banks:
                continue
            w, s = banks[full]
            new = TritonW4Linear(
                w.to(child.weight.device), s.to(child.weight.device),
                bias=child.bias.to(child.weight.device) if child.bias is not None else None)
            setattr(module, child_name, new)
            replaced += 1
    require(replaced == len(banks),
            f"install_banks: replaced {replaced} != {len(banks)} banks")
    return replaced
