"""Our specification of the fp16 Newton-Schulz track: the bit oracle of its kernels.

The module gives the result that ``mockingbird.kernels.newton_schulz_fp16`` must
calculate, one matrix at a time. Torch emulates each rounding point of the kernels in
fp64 and fp32: the fp32 FMA with one rounding (:func:`fma32`), the fp16 and fp8
stores, and the fp64 arithmetic of the scales. The fp16 kernels have no bit relation
to the bf16 iteration of ``tests/common/ns_bf16_spec.py``.

The norm of item 1 is an integer sum (a fixed-point bound), and the fp64 norm of item
D1 adds its terms in a fixed sequence, thus torch can calculate the two norms again.
The GEMM accumulators come from :func:`chain_product`, not from cuBLAS, because a
cuBLAS kernel can split k.

The GEMM accumulators. A tensor-core accumulator is not a plain fp32 sum, thus no
element-wise emulation gives its bits. In this specification each accumulator is one
chain of sm_90 wgmma instructions from zero: the k16 chunks of the fp16 products in
increasing k, and for the split step first the k32 chunks of the fp8 products. On
CUDA, :func:`_chain_kernel` computes the chain, a short Triton kernel with 64 × 64
tiles (one warp group, thus wgmma) and no other logic. On the CPU the accumulators
are fp32 sums of the exact products: the arithmetic of the scales stays exact, but
the bits are not those of the GPU.

The two scalings (``SCALINGS``). "default" is the scaling of the bf16 iteration
(``ns_bf16_spec.py``): X0 = G / (‖G‖_F·margin + eps), with no split storage (items D1
to D5).
"robust" is the scaling of the Mockingbird optimizer: the S4 normalization and the
fp8 split storage of X in each step (items 1 to 6).

One matrix with the robust scaling, with m <= n the sides of X (the transpose of a
tall input):

1. The norm bound. Chunks of 4096 values of the row-major input: the chunk maximum
   (a NaN counts as 0) and the int64 sum of ceil(x²·2^(40 − 2e)), with e the frexp
   exponent of the chunk maximum. Each chunk sum moves to the exponent E of the matrix
   maximum with a ceiling shift of 2·(E − e) + 10 bits, and the int64 total T gives
   the bound T·2^(2E − 30) of Σ G².
2. k0 = clamp(14 − E, ±200) and ka1 = clamp(14 − e(bound·2^(2·k0)·1.001), ±200).
3. X̂ = fp16(G·f1·f2) with 2^k0 = f1·f2, and R̂ = fp8(2^6·(G·2^k0 − X̂)).
4. Step 1: v = fp32(X̂ X̂ᵀ)·2^ka1, Â = fp16(v). The S4 sum T4 = Σ over i >= j of
   w·trunc(min(fp32(v²)·2^32, 2^62)), w = 2 below the diagonal and 1 on it.
   T_up = T4 + m² + (T4 >> 22), S4 = (T_up·2^-32·2^(−2·ka1))^¼·2^−k0,
   s = 1 / (S4·margin + eps), t = s·2^−k0, u0 = S4·s·1.0001.
5. Each step with (E_k, Γ_k) of :func:`step_bounds`: u2 = u², B̄ = |b|·u2 + |c|·u2²,
   ū = min(E_k, Γ_k·u0)·1.05, ka = exp(u2) (ka1 in step 1), kb = exp(B̄), kx = exp(ū)
   with exp(v) = clamp(14 − e(v), ±200), the fp32 scalars α1 = t²·2^ka, α2 =
   c·2^(kb − 2ka), β2 = b·2^(kb − ka) (step 1 adds t⁴ to α2 and t² to β2), α3 =
   2^(kx − kb)·t, β3 = a·2^kx·t, and

       Â  = fp16(α1·X̂ X̂ᵀ),
       B̂  = fp16(fma(Â Â, α2, fp32(β2·Â))),           B̂₈ = fp8(2^-6·B̂),
       X′ = fma(B̂₈·R̂ + B̂·X̂, α3, fp32(β3·(X̂ + 2^-6·R̂))),
       X̂ = fp16(X′),  R̂ = fp8(2^6·(X′ − X̂)),

   then t = 2^−kx and u = ū.
6. The output is (X̂ + 2^-6·R̂)·g1·g2 with 2^−kx = g1·g2 of the last step.

The residual steps k of the robust scaling, from 0 to the number of steps S. The
preset is 3 for the schedule CERT6_ROBUST and S for another schedule (the preset of
the kernels). Item 3 makes R̂ only if k >= 1. Step s (from 1) with s <= k has the
item-5 update. A step with s > k has the update of item D4: X̂ = fp16(fma(B̂·X̂, α3,
fp32(β3·X̂))), with no B̂₈. Step s makes R̂ only if s < k, or if k = S. Thus step k < S
reads R̂ and writes only X̂. For k < S, the output is fp32(X̂)·g1·g2 (item D5).

One matrix with the default scaling:

D1. The norm. The maximum of |G| as in item 1. The fp64 sum of squares in a fixed
    order: the square of an fp32 value is exact in fp64, thus only the adds round.
    Each chunk of 4096 values adds its squares in pairs: each round adds the values
    2i and 2i + 1, until one value stays (:func:`_pairwise_sum`). The chunk sums go
    into 1024 lanes, zero past the last chunk: lane j adds the chunk sums j, 1024 + j,
    2048 + j and so on, in that sequence. Then the lanes add in pairs.
D2. k0 = clamp(14 − E, ±200), N = sqrt(sum), s = 1 / (N·margin + eps) (0 if the
    denominator is not above 0), t = s·2^−k0 and u0 = N·s·1.0001.
D3. X̂ = fp16(G·f1·f2) with 2^k0 = f1·f2. X has no residual.
D4. Each step as in item 5, with ka = exp(u2) also in step 1 and no t² or t⁴ in α2
    and β2:

       Â  = fp16(α1·X̂ X̂ᵀ),
       B̂  = fp16(fma(Â Â, α2, fp32(β2·Â))),
       X̂  = fp16(fma(B̂·X̂, α3, fp32(β3·X̂))).

D5. The output is fp32(X̂)·g1·g2 with 2^−kx = g1·g2 of the last step.

The constants are the fp32 values of 1.0125, 1e-7, 1.0001, 1.05 and 1.001, widened to
fp64. Each fp64 scalar operation rounds to nearest one time.

Public names: :data:`SCALINGS`, :func:`fma32`, :func:`step_bounds`, :func:`ns_fp16`,
:func:`ns_exact`, :func:`s4_of_input`, :func:`chain_product`.
"""

from __future__ import annotations

import functools
import math
import struct
from collections.abc import Sequence

import torch
import triton
import triton.language as tl

from mockingbird.schedules import CERT6_ROBUST

__all__ = [
    "PRESET_RESIDUAL_STEPS",
    "SCALINGS",
    "chain_product",
    "fma32",
    "ns_exact",
    "ns_fp16",
    "preset_residual_steps",
    "s4_of_input",
    "step_bounds",
]

SCALINGS = ("default", "robust")
# The residual steps k of CERT6_ROBUST when the caller gives None: the fp8 split in
# the steps 1 to 3. Another schedule gets the split in each step.
PRESET_RESIDUAL_STEPS = 3
ORTHO_MARGIN = 1.0125
ORTHO_EPS = 1e-7
NORM_CHUNK = 4096
# The lanes of the sum of the chunk sums of one matrix (item D1).
NORM_LANES = 1024
NORM_BITS = 40
NORM_SHIFT = 10
NORM_TERM_CAP = 2.0 ** (NORM_BITS + 1)
STORE_LIMIT_LOG2 = 14
EXP_CLAMP = 200
S4_FRACTION_BITS = 32
S4_TERM_LIMIT = 2.0**62
S4_ROUND_SHIFT = 22
RESID_EXP = 6
FP8_DOWN_EXP = 6
FP8_MAX = 448.0


def _fp32_value(value: float) -> float:
    """Give the fp32 rounding of ``value`` as a Python float."""
    return float(torch.tensor(value, dtype=torch.float32))


MARGIN = _fp32_value(ORTHO_MARGIN)
EPS = _fp32_value(ORTHO_EPS)
U_MARGIN = _fp32_value(1.0001)
ROUNDING_MARGIN = _fp32_value(1.05)
GRAM_MARGIN = _fp32_value(1.001)


# ── fp32 rounding ───────────────────────────────────────────────────────────


def fma32(a: torch.Tensor, b: torch.Tensor | float, c: torch.Tensor) -> torch.Tensor:
    """Give fp32(a·b + c) with one rounding to nearest even: ``fma.rn.f32``.

    The fp64 product of two fp32 values is exact. The fp64 sum s rounds, and the
    TwoSum error e gives s + e = a·b + c exactly. The fp32 rounding of s is the fp32
    rounding of a·b + c, except when s is the midpoint of two fp32 neighbors and
    e ≠ 0: the exact value is then above (e > 0) or below (e < 0) the midpoint.
    NaN and inf give the IEEE result. O(numel).
    """
    product = a.double() * (b.double() if isinstance(b, torch.Tensor) else float(b))
    addend = c.double()
    total = product + addend
    virtual = total - product
    error = (product - (total - virtual)) + (addend - virtual)
    rounded = total.float()
    wide = rounded.double()
    low = torch.where(
        wide > total,
        torch.nextafter(rounded, torch.full_like(rounded, -math.inf)),
        rounded,
    )
    high = torch.where(
        wide < total,
        torch.nextafter(rounded, torch.full_like(rounded, math.inf)),
        rounded,
    )
    tie = (low != high) & (total == (low.double() + high.double()) * 0.5)
    return torch.where(
        tie & (error > 0), high, torch.where(tie & (error < 0), low, rounded)
    )


def _fp8(values: torch.Tensor) -> torch.Tensor:
    """Give fp32 values in fp8 e4m3, to nearest even, with saturation at ±448."""
    return values.clamp(-FP8_MAX, FP8_MAX).to(torch.float8_e4m3fn)


# ── Scalars ─────────────────────────────────────────────────────────────────


def _frexp_exponent(value: float) -> int:
    """Give the frexp exponent of an fp64 value: 0 for zero, inf, NaN and subnormal."""
    biased = (struct.unpack("<q", struct.pack("<d", value))[0] >> 52) & 0x7FF
    return 0 if biased in (0, 0x7FF) else biased - 1022


def _store_exp(bound: float) -> int:
    """Give the exponent k with bound·2^k < 2^14, in ±200."""
    return max(-EXP_CLAMP, min(EXP_CLAMP, STORE_LIMIT_LOG2 - _frexp_exponent(bound)))


def _factors(exponent: int) -> tuple[float, float]:
    """Give two normal fp32 factors f1·f2 = 2^exponent, f1 = 2^floor(exponent / 2)."""
    half = exponent // 2
    return _fp32_value(2.0**half), _fp32_value(2.0 ** (exponent - half))


def _wrap64(value: int) -> int:
    """Give ``value`` modulo 2^64 as a signed int64."""
    value &= (1 << 64) - 1
    return value - (1 << 64) if value >= 1 << 63 else value


def _sqrt(value: float) -> float:
    """Give the IEEE fp64 square root: NaN for a negative value, as the kernel."""
    return math.sqrt(value) if value >= 0 or math.isnan(value) else math.nan


@functools.lru_cache(maxsize=16)
def step_bounds(
    coeffs: tuple[tuple[float, float, float], ...], margin: float = ORTHO_MARGIN
) -> tuple[tuple[float, float], ...]:
    """Give (E_k, Γ_k) of each step from the composition F_k of the first k steps.

    E_k = max |F_k(s)| and Γ_k = max |F_k(s)| / s for s in (0, 1/margin], on 400000
    linear and 2001 logarithmic points in fp64, over the range widened by 0.1 %.
    """
    top = 1.0 / margin * 1.001
    points = torch.cat(
        [
            torch.logspace(-12, 0, 2001, dtype=torch.float64) * top,
            torch.linspace(0.0, top, 400001, dtype=torch.float64)[1:],
        ]
    )
    values = points.clone()
    bounds = []
    for coef_a, coef_b, coef_c in coeffs:
        values = coef_a * values + coef_b * values**3 + coef_c * values**5
        bounds.append((float(values.abs().max()), float((values.abs() / points).max())))
    return tuple(bounds)


def _norm_bound(g32: torch.Tensor) -> tuple[float, float]:
    """Give (the maximum of |G|, NaN as 0, the fixed-point bound of Σ G²): item 1."""
    flat = g32.reshape(-1)
    pad = (-flat.numel()) % NORM_CHUNK
    if pad:
        flat = torch.cat([flat, flat.new_zeros(pad)])
    chunks = flat.view(-1, NORM_CHUNK)
    magnitude = chunks.abs()
    magnitude = torch.where(
        torch.isnan(magnitude), torch.zeros_like(magnitude), magnitude
    )
    chunk_max = magnitude.amax(dim=1).double().cpu()
    exponents = [_frexp_exponent(float(value)) for value in chunk_max]
    scale = torch.tensor(
        [2.0 ** (NORM_BITS - 2 * exponent) for exponent in exponents],
        dtype=torch.float64,
        device=chunks.device,
    )
    wide = chunks.double()
    scaled = (wide * wide) * scale[:, None]
    cap = torch.full_like(scaled, NORM_TERM_CAP)
    terms = torch.where(scaled < NORM_TERM_CAP, torch.ceil(scaled), cap).to(torch.int64)
    chunk_sums = [int(value) for value in terms.sum(dim=1).cpu()]
    matrix_max = float(chunk_max.max())
    matrix_exp = _frexp_exponent(matrix_max)
    total = 0
    for chunk_sum, exponent in zip(chunk_sums, exponents, strict=True):
        shift = min(max(2 * (matrix_exp - exponent) + NORM_SHIFT, 0), 62)
        total += (chunk_sum + (1 << shift) - 1) >> shift
    total = _wrap64(total)
    return matrix_max, float(total) * 2.0 ** (2 * matrix_exp - NORM_BITS + NORM_SHIFT)


def _pairwise_sum(values: torch.Tensor) -> torch.Tensor:
    """Give the fp64 sum of the last axis in pairs: each round adds 2i and 2i + 1.

    The last axis has a power-of-two size. Each round is one fp64 add of two values,
    thus the rounding of the sum does not depend on a reduction order of torch.
    O(numel).
    """
    while values.shape[-1] > 1:
        values = values[..., 0::2] + values[..., 1::2]
    return values[..., 0]


def _default_norm(g32: torch.Tensor) -> tuple[float, float]:
    """Give (the maximum of |G| with NaN as 0, Σ G² in fp64 in the fixed order) (D1).

    O(numel).
    """
    flat = g32.reshape(-1)
    pad = (-flat.numel()) % NORM_CHUNK
    if pad:
        flat = torch.cat([flat, flat.new_zeros(pad)])
    chunks = flat.view(-1, NORM_CHUNK)
    magnitude = chunks.abs()
    magnitude = torch.where(
        torch.isnan(magnitude), torch.zeros_like(magnitude), magnitude
    )
    wide = chunks.double()
    chunk_sums = _pairwise_sum(wide * wide)
    pad = (-chunk_sums.numel()) % NORM_LANES
    if pad:
        chunk_sums = torch.cat([chunk_sums, chunk_sums.new_zeros(pad)])
    lanes = torch.zeros(NORM_LANES, dtype=torch.float64, device=chunk_sums.device)
    for block in chunk_sums.view(-1, NORM_LANES):
        lanes = lanes + block
    return float(magnitude.max()), float(_pairwise_sum(lanes))


def _s4_sum(v: torch.Tensor) -> int:
    """Give the integer S4 sum of the lower triangle of v = 2^ka1·fp32(X̂ X̂ᵀ): item 4."""
    square = (v.float() * v.float()).double() * 2.0**S4_FRACTION_BITS
    square = torch.where(
        square < S4_TERM_LIMIT, square, torch.full_like(square, S4_TERM_LIMIT)
    )
    terms = square.to(torch.int64)
    total = 2 * int(torch.tril(terms, -1).sum()) + int(torch.diagonal(terms).sum())
    return _wrap64(total)


def _schedule(
    coeffs: tuple[tuple[float, float, float], ...],
    k0: int,
    ka1: int,
    total: int,
    rows: int,
) -> tuple[list[tuple[float, float, float, float, float]], tuple[float, float], float]:
    """Give (α1, α2, β2, α3, β3) of each step, the output factors and S4: items 4, 5."""
    t_up = _wrap64(total + rows * rows + (total >> S4_ROUND_SHIFT))
    fourth = float(t_up) * 2.0 ** (-S4_FRACTION_BITS)
    s4 = _sqrt(_sqrt(fourth * 2.0 ** (-2 * ka1))) * 2.0 ** (-k0)
    denominator = s4 * MARGIN + EPS
    scale = 1.0 / denominator if denominator > 0 else 0.0
    t = scale * 2.0 ** (-k0)
    u0 = s4 * scale * U_MARGIN
    steps, factors = _steps(coeffs, t, u0, ka1)
    return steps, factors, s4


def _default_schedule(
    coeffs: tuple[tuple[float, float, float], ...], k0: int, sum_squares: float
) -> tuple[list[tuple[float, float, float, float, float]], tuple[float, float]]:
    """Give (α1, α2, β2, α3, β3) of each step and the output factors (items D2, D4)."""
    norm = _sqrt(sum_squares)
    denominator = norm * MARGIN + EPS
    scale = 1.0 / denominator if denominator > 0 else 0.0
    t = scale * 2.0 ** (-k0)
    u0 = norm * scale * U_MARGIN
    return _steps(coeffs, t, u0, None)


def _steps(
    coeffs: tuple[tuple[float, float, float], ...],
    t: float,
    u0: float,
    ka1: int | None,
) -> tuple[list[tuple[float, float, float, float, float]], tuple[float, float]]:
    """Give (α1, α2, β2, α3, β3) of each step and the output factors (item 5).

    With ``ka1`` (the robust scaling), step 1 keeps the exponent ka1 of Â, and α2 and
    β2 of step 1 carry t⁴ and t². With None (the default scaling), each step has
    ka = exp(u2) and α1 = t²·2^ka. O(steps), after :func:`step_bounds`.
    """
    u = u0
    kx = 0
    steps = []
    for index, ((coef_a, coef_b, coef_c), (envelope, gain)) in enumerate(
        zip(coeffs, step_bounds(coeffs), strict=True)
    ):
        u2 = u * u
        b_bound = abs(coef_b) * u2 + abs(coef_c) * u2 * u2
        u_next = min(envelope, gain * u0) * ROUNDING_MARGIN
        kb, kx = _store_exp(b_bound), _store_exp(u_next)
        t2 = t * t
        if index == 0 and ka1 is not None:
            alpha1 = 2.0**ka1
            alpha2 = coef_c * 2.0 ** (kb - 2 * ka1) * t2 * t2
            beta2 = coef_b * 2.0 ** (kb - ka1) * t2
        else:
            ka = _store_exp(u2)
            alpha1 = t2 * 2.0**ka
            alpha2 = coef_c * 2.0 ** (kb - 2 * ka)
            beta2 = coef_b * 2.0 ** (kb - ka)
        alpha3 = 2.0 ** (kx - kb) * t
        beta3 = coef_a * 2.0**kx * t
        steps.append(
            tuple(
                _fp32_value(value) for value in (alpha1, alpha2, beta2, alpha3, beta3)
            )
        )
        t = 2.0 ** (-kx)
        u = u_next
    return steps, _factors(-kx)  # type: ignore[return-value]


# ── GEMM accumulators ───────────────────────────────────────────────────────

_CHAIN_BLOCK = 64


@triton.jit
def _chain_kernel(
    b8_ptr,  # (rows, inner) fp8 e4m3 contiguous, or a placeholder without FP8
    r8t_ptr,  # (cols, inner) fp8 e4m3 contiguous: the K-major second fp8 operand
    b_ptr,  # (rows, inner) fp16 contiguous
    x_ptr,  # (inner, cols) fp16 contiguous
    c_ptr,  # (rows, cols) fp32 contiguous
    cols,  # a multiple of BLOCK
    inner,  # a multiple of BLOCK
    FP8: tl.constexpr,
    BLOCK: tl.constexpr,
):
    """Give one BLOCK × BLOCK tile of the chain: the fp8 chunks (FP8), then the fp16.

    Each k step is one tl.dot into the same fp32 accumulator, from zero, in increasing
    k. The sizes have zero padding to multiples of BLOCK, thus no load has a mask.
    """
    col_blocks = cols // BLOCK
    offs_row = ((tl.program_id(0) // col_blocks) * BLOCK + tl.arange(0, BLOCK)).to(
        tl.int64
    )
    offs_col = ((tl.program_id(0) % col_blocks) * BLOCK + tl.arange(0, BLOCK)).to(
        tl.int64
    )
    accumulator = tl.zeros((BLOCK, BLOCK), dtype=tl.float32)
    if FP8:
        for k_start in range(0, inner, BLOCK):
            offs_k = k_start + tl.arange(0, BLOCK)
            b8_tile = tl.load(b8_ptr + offs_row[:, None] * inner + offs_k[None, :])
            r8_tile = tl.load(r8t_ptr + offs_col[None, :] * inner + offs_k[:, None])
            accumulator = tl.dot(b8_tile, r8_tile, accumulator)
    for k_start in range(0, inner, BLOCK):
        offs_k = k_start + tl.arange(0, BLOCK)
        b_tile = tl.load(b_ptr + offs_row[:, None] * inner + offs_k[None, :])
        x_tile = tl.load(x_ptr + offs_k[:, None] * cols + offs_col[None, :])
        accumulator = tl.dot(b_tile, x_tile, accumulator)
    tl.store(c_ptr + offs_row[:, None] * cols + offs_col[None, :], accumulator)


def _padded(tensor: torch.Tensor, rows: int, cols: int) -> torch.Tensor:
    """Give a contiguous copy with zero rows and columns at the end (fp8 as bytes)."""
    if tensor.dtype == torch.float8_e4m3fn:
        raw = torch.nn.functional.pad(tensor.view(torch.uint8), (0, cols, 0, rows))
        return raw.view(torch.float8_e4m3fn).contiguous()
    return torch.nn.functional.pad(tensor, (0, cols, 0, rows)).contiguous()


def chain_product(
    b: torch.Tensor,
    x: torch.Tensor,
    b8: torch.Tensor | None = None,
    r8: torch.Tensor | None = None,
) -> torch.Tensor:
    """Give the fp32 accumulator of b @ x, after the fp8 chain b8 @ r8 if b8 is given.

    b is (rows, inner) and x (inner, cols) fp16. b8 and r8 have the same shapes in
    fp8 e4m3. On CUDA, one chain from zero (the module docstring). On the CPU, the
    fp32 sums of the exact products. O(rows·inner·cols).
    """
    rows, inner = b.shape
    cols = x.shape[1]
    if not b.is_cuda:
        product = b.float() @ x.float()
        if b8 is not None:
            product = product + b8.float() @ r8.float()
        return product
    pad_rows, pad_inner = -rows % _CHAIN_BLOCK, -inner % _CHAIN_BLOCK
    pad_cols = -cols % _CHAIN_BLOCK
    b_pad = _padded(b, pad_rows, pad_inner)
    x_pad = _padded(x, pad_inner, pad_cols)
    fp8 = b8 is not None
    b8_pad = _padded(b8, pad_rows, pad_inner) if fp8 else b_pad
    r8t_pad = _padded(r8.mT, pad_cols, pad_inner) if fp8 else b_pad
    total_rows, total_cols = rows + pad_rows, cols + pad_cols
    out = torch.empty(total_rows, total_cols, dtype=torch.float32, device=b.device)
    tiles = (total_rows // _CHAIN_BLOCK) * (total_cols // _CHAIN_BLOCK)
    with torch.cuda.device(b.device):
        _chain_kernel[(tiles,)](
            b8_pad,
            r8t_pad,
            b_pad,
            x_pad,
            out,
            total_cols,
            inner + pad_inner,
            FP8=fp8,
            BLOCK=_CHAIN_BLOCK,
            num_warps=4,
            enable_fp_fusion=False,
        )
    return out[:rows, :cols]


def _lower_mirror(values: torch.Tensor) -> torch.Tensor:
    """Give the symmetric matrix of the lower triangle: a selection that keeps a -0."""
    rows, cols = values.shape[-2:]
    lower = torch.ones(rows, cols, dtype=torch.bool, device=values.device).tril()
    return torch.where(lower, values, values.mT)


# ── The iteration ───────────────────────────────────────────────────────────


def _fp16_matrix(
    g32: torch.Tensor,
    transposed: bool,
    coeffs: tuple[tuple[float, float, float], ...],
    robust: bool,
    trace: list | None,
    index: int,
    residual_steps: int = 0,
) -> torch.Tensor:
    """Give the fp32 result of one matrix in the frame of the iteration (m × n).

    ``robust``: items 1 to 6 with ``residual_steps`` k, else items D1 to D5 (the
    module docstring).
    """
    resid_up, resid_down = _fp32_value(2.0**RESID_EXP), _fp32_value(2.0**-RESID_EXP)
    b8_down = _fp32_value(2.0**-FP8_DOWN_EXP)
    if robust:
        matrix_max, bound = _norm_bound(g32)
    else:
        matrix_max, sum_squares = _default_norm(g32)
    k0 = _store_exp(matrix_max)
    factor1, factor2 = _factors(k0)
    x = (g32.mT if transposed else g32).contiguous()
    value = x * factor1 * factor2
    X = value.to(torch.float16)
    if trace is not None:
        trace.append((index, "X0", 0, float(X.float().abs().max())))
    R = None
    if robust:
        if residual_steps > 0:
            R = _fp8((value - X.float()) * resid_up)
            if trace is not None:
                trace.append((index, "R", 0, float(R.float().abs().max())))
        ka1 = _store_exp(bound * 2.0 ** (2 * k0) * GRAM_MARGIN)
        gram = chain_product(X, X.mT.contiguous()) * _fp32_value(2.0**ka1)
        steps, (out1, out2), _ = _schedule(coeffs, k0, ka1, _s4_sum(gram), X.shape[0])
    else:
        steps, (out1, out2) = _default_schedule(coeffs, k0, sum_squares)
    for step, (alpha1, alpha2, beta2, alpha3, beta3) in enumerate(steps):
        if robust and step == 0:
            A = _lower_mirror(gram.to(torch.float16))
        else:
            A = _lower_mirror(
                (chain_product(X, X.mT.contiguous()) * alpha1).to(torch.float16)
            )
        B = _lower_mirror(
            fma32(chain_product(A, A), alpha2, A.float() * beta2).to(torch.float16)
        )
        stored = [("A", A), ("B", B)]
        if R is None:
            accumulator = chain_product(B, X)
            x_value = X.float()
        else:
            B8 = _fp8(B.float() * b8_down)
            accumulator = chain_product(B, X, B8, R)
            x_value = X.float() + R.float() * resid_down
        value = fma32(accumulator, alpha3, x_value * beta3)
        X = value.to(torch.float16)
        stored.append(("X", X))
        keep_residual = residual_steps == len(steps) or step + 1 < residual_steps
        if R is not None and keep_residual:
            R = _fp8((value - X.float()) * resid_up)
            stored.append(("R", R))
        else:
            R = None
        if trace is not None:
            trace += [
                (index, name, step + 1, float(tensor.float().abs().max()))
                for name, tensor in stored
            ]
    # No add without a residual: -0 + 0 is +0, and the kernels keep the sign of a zero.
    result = X.float() if R is None else X.float() + R.float() * resid_down
    return result * out1 * out2


def preset_residual_steps(schedule: tuple[tuple[float, float, float], ...]) -> int:
    """Give the residual steps k of a robust call with None: 3 for CERT6_ROBUST, else S.

    The preset of the kernels (the module docstring). O(steps).
    """
    return PRESET_RESIDUAL_STEPS if schedule == CERT6_ROBUST else len(schedule)


def _check_scaling(scaling: str) -> bool:
    """Give True for the robust scaling and False for the default scaling.

    Raises:
        ValueError: If ``scaling`` is not one of SCALINGS
    """
    if scaling not in SCALINGS:
        raise ValueError(f"scaling must be one of {SCALINGS}, got {scaling!r}")
    return scaling == "robust"


def ns_fp16(
    G: torch.Tensor,
    coeffs: Sequence[Sequence[float]],
    out_dtype: torch.dtype = torch.float32,
    trace: list | None = None,
    *,
    scaling: str,
    residual_steps: int | None = None,
) -> torch.Tensor:
    """Give the result of the fp16 track for each matrix of a stack (module docstring).

    Args:
        G: (rows, cols) or (batch, rows, cols), fp32, bf16 or fp16, on CUDA for the
            bits of the kernels
        coeffs: The (a, b, c) of each step
        out_dtype: fp32, fp16 or bf16
        trace: If a list, it gets one (matrix, name, step, amax) tuple for each
            stored tensor ("X0", "R", "A", "B", "X"). The default scaling has no "R"
        scaling: "default" (items D1 to D5) or "robust" (items 1 to 6)
        residual_steps: The residual steps k of the robust scaling, from 0 to the
            steps. None gives the preset of the kernels
            (:func:`preset_residual_steps`). The default scaling must give None

    Returns:
        A tensor of ``out_dtype`` with the shape of G. A tall stack gives the
        transposed view of a contiguous (batch, cols, rows) tensor, the layout of the
        kernels. O(steps·batch·m²·n)

    Raises:
        ValueError: If ``scaling`` is not one of SCALINGS, or if ``residual_steps``
            is not valid for the scaling
    """
    robust = _check_scaling(scaling)
    schedule = tuple((float(a), float(b), float(c)) for a, b, c in coeffs)
    if residual_steps is None:
        residual_steps = preset_residual_steps(schedule) if robust else 0
    elif not robust or not 0 <= residual_steps <= len(schedule):
        raise ValueError(
            f"residual_steps must be None or 0 to {len(schedule)} with the robust "
            f"scaling, got {residual_steps!r} with scaling={scaling!r}"
        )
    squeeze = G.ndim == 2
    stack = G.unsqueeze(0) if squeeze else G
    batch, rows, cols = stack.shape
    transposed = rows > cols
    shape = (batch, cols, rows) if transposed else (batch, rows, cols)
    out = torch.empty(shape, dtype=out_dtype, device=G.device)
    for index in range(batch):
        result = _fp16_matrix(
            stack[index].float(),
            transposed,
            schedule,
            robust,
            trace,
            index,
            residual_steps,
        )
        out[index] = result.to(out_dtype)
    out = out.mT if transposed else out
    return out.squeeze(0) if squeeze else out


def ns_exact(
    G: torch.Tensor, coeffs: Sequence[Sequence[float]], *, scaling: str
) -> torch.Tensor:
    """Give the iteration in fp64 with the normalization of a scaling and a schedule.

    The robust scaling: X0 = G / (S4·1.0125 + 1e-7) with S4 = ‖G Gᵀ‖_F^½ from the
    smaller Gram matrix. The default scaling: X0 = G / (‖G‖_F·1.0125 + 1e-7). Then, on
    the transpose of a tall input, A = X Xᵀ, B = b·A + c·A A, X ← a·X + B X. Returns
    fp64. O(steps·batch·m²·n).

    Raises:
        ValueError: If ``scaling`` is not one of SCALINGS
    """
    robust = _check_scaling(scaling)
    Gd = G.double()
    if robust:
        gram = Gd @ Gd.mT if Gd.size(-2) <= Gd.size(-1) else Gd.mT @ Gd
        norm = torch.linalg.vector_norm(gram, dim=(-2, -1), keepdim=True).sqrt()
    else:
        norm = torch.linalg.vector_norm(Gd, dim=(-2, -1), keepdim=True)
    transposed = Gd.size(-2) > Gd.size(-1)
    X = Gd.mT if transposed else Gd
    denominator = norm * ORTHO_MARGIN + ORTHO_EPS
    X = X * torch.where(
        denominator > 0, 1.0 / denominator, torch.zeros_like(denominator)
    )
    for coef_a, coef_b, coef_c in coeffs:
        A = X @ X.mT
        X = coef_a * X + (coef_b * A + coef_c * A @ A) @ X
    return X.mT if transposed else X


def s4_of_input(
    G: torch.Tensor, coeffs: Sequence[Sequence[float]]
) -> tuple[float, float, float]:
    """Give S4 of the specification, and S4 and σ_max of the fp16 input X̂·2^-k0 in fp64.

    For one fp32 matrix (rows, cols). The first value must bound the two others from
    above, within the fp32 rounding of the GEMM.
    """
    g32 = G.float()
    schedule = tuple((float(a), float(b), float(c)) for a, b, c in coeffs)
    matrix_max, bound = _norm_bound(g32)
    k0 = _store_exp(matrix_max)
    ka1 = _store_exp(bound * 2.0 ** (2 * k0) * GRAM_MARGIN)
    factor1, factor2 = _factors(k0)
    x = (g32.mT if g32.shape[0] > g32.shape[1] else g32).contiguous()
    X = (x * factor1 * factor2).to(torch.float16)
    gram = chain_product(X, X.mT.contiguous()) * _fp32_value(2.0**ka1)
    _, _, s4 = _schedule(schedule, k0, ka1, _s4_sum(gram), X.shape[0])
    Xd = X.double() * 2.0 ** (-k0)
    exact = float(torch.linalg.matrix_norm(Xd @ Xd.mT).sqrt())
    return s4, exact, float(torch.linalg.matrix_norm(Xd, ord=2))
