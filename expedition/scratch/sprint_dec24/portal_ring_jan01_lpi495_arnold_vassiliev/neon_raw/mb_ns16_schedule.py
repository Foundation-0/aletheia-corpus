"""The scale schedule of the fp16 Newton-Schulz track: the bounds and the fp64 scalars.

The power-of-two scales. Each stored fp16 tensor of the track (X̂, Â, B̂) is its true
value times a power of two, with one exponent for each matrix and each step. Each
exponent is 14 minus the binary exponent of a bound of the tensor (:func:`store_exp`),
thus each stored value is below 2^14, four times below the fp16 maximum. A power of
two is exact, and the GEMM epilogues remove it.

The bounds. A step maps each singular value s of X to a·s + b·s³ + c·s⁵. Thus after k
steps the largest singular value is at most min(E_k, Γ_k·u0)·1.05, with E_k the
largest |F_k| and Γ_k the largest |F_k(s)| / s of the composition F_k of the first k
steps (:func:`step_bounds`), and u0 the bound of the input. An entry of A = X Xᵀ is at
most u², and an entry of B = b·A + c·A A is at most |b|·u² + |c|·u⁴. The margin 1.05
is for the rounding of the body, and it does not compound.

The norms of the robust scaling. The input scale 2^k0 comes from the maximum of |G|.
The normalization is S4 = ‖G Gᵀ‖_F^½: S4 >= σ_max, thus X0 = G / (S4·margin + eps)
has each singular value in [0, 1/margin], and each singular value moves up by
‖G‖_F / S4 >= 1. The step-1 level of A = X Xᵀ adds S4 in fixed point: each S4 term is
an integer, thus the order in which the tiles add their parts does not change the
sum. The step-1 scale of Â comes before S4, from an upper bound of ‖X̂‖_F² that the
norm level adds in fixed point too (:func:`chunk_norm`, :func:`norm_bound`). Thus no
fp64 sum of data depends on an order.

The norm of the default scaling. X0 = G / (‖G‖_F·margin + eps), and ‖G‖_F² is an fp64
sum with a fixed sequence of adds: the squares of each chunk in pairs
(:func:`default_chunk_norm`, :func:`pairwise_sum`), then the chunk sums of each lane
in sequence, then the lanes in pairs (:func:`default_schedule`). Each square is exact
in fp64, and each round adds two values, thus the grid and the layout do not change
the sum. The schedule level writes the full row of the matrix.

The arithmetic of the scalars is fp64, one rounding to nearest for each operation, in
the sequence of the specification. The kernels disable FP fusion, thus the compiler
does not contract a product and an add. The margins are fp32 values, widened to fp64
(``FP32_*``).

The tables. The coefficient table holds ``COEF_FIELDS`` (fp64) for each step. The
schedule table has one fp32 row of :func:`schedule_width` values for each matrix: the
columns of ``SCHEDULE_FIELDS``, then ``STEP_FIELDS`` for each step.

Public names: the constants, :data:`CERT6_ROBUST`, :data:`CERT7_ROBUST`,
:data:`CERT8_ROBUST`, :data:`CLIENT_5`, :func:`step_bounds`, :func:`coefficient_rows`,
:func:`schedule_width`, and the device functions :func:`pow2_f64`,
:func:`frexp_exponent`, :func:`store_exp`, :func:`chunk_norm`, :func:`norm_bound`,
:func:`schedule_matrix`, :func:`pairwise_sum`, :func:`default_chunk_norm`,
:func:`default_schedule`, :func:`s4_tile_part`, :func:`s4_loads`, :func:`s4_step1` and
:func:`s4_rest`.
"""

from __future__ import annotations

import functools

import torch
import triton
import triton.language as tl

from mockingbird.kernels.newton_schulz import STABLE_EXPRESS_COEFFS
from mockingbird.schedules import CERT6_ROBUST, CERT7_ROBUST, CERT8_ROBUST, Schedule

__all__ = [
    "CERT6_ROBUST",
    "CERT7_ROBUST",
    "CERT8_ROBUST",
    "CLIENT_5",
    "COEF_FIELDS",
    "SCHEDULE_FIELDS",
    "STEP_FIELDS",
    "chunk_norm",
    "coefficient_rows",
    "default_chunk_norm",
    "default_schedule",
    "frexp_exponent",
    "norm_bound",
    "pairwise_sum",
    "pow2_f64",
    "s4_loads",
    "s4_rest",
    "s4_step1",
    "s4_tile_part",
    "schedule_matrix",
    "schedule_width",
    "step_bounds",
    "store_exp",
]

# ── Schedules ───────────────────────────────────────────────────────────────

# CERT6_ROBUST, CERT7_ROBUST and CERT8_ROBUST, the certified schedules of the robust
# scaling, and the type Schedule come from mockingbird.schedules: the torch path reads
# the same values.
#: The 5-step schedule of the default scaling: the five base steps of the bf16
#: iteration (``newton_schulz.STABLE_EXPRESS_COEFFS``).
CLIENT_5: Schedule = tuple(
    tuple(float(v) for v in step) for step in STABLE_EXPRESS_COEFFS
)

# ── Constants ───────────────────────────────────────────────────────────────


def _fp32_value(value: float) -> float:
    """Give the fp32 rounding of ``value`` as a Python float."""
    return float(torch.tensor(value, dtype=torch.float32))


# Each stored fp16 value is below 2^STORE_LIMIT_LOG2. The exponents stay in ±EXP_CLAMP.
STORE_LIMIT_LOG2 = 14
EXP_CLAMP = 200
# The margin and the epsilon of the normalization: X0 = G / (norm·margin + eps).
ORTHO_MARGIN = 1.0125
ORTHO_EPS = 1e-7
# The bound margins: the rounding of the body, the bound u0 of the input, and the bound
# of the entries of X̂ X̂ᵀ before S4 ((1 + 2^-11)² < 1.001 covers the fp16 input).
ROUNDING_MARGIN = 1.05
U_MARGIN = 1.0001
GRAM_BOUND_MARGIN = 1.001
FP32_MARGIN = _fp32_value(ORTHO_MARGIN)
FP32_EPS = _fp32_value(ORTHO_EPS)
FP32_ROUNDING_MARGIN = _fp32_value(ROUNDING_MARGIN)
FP32_U_MARGIN = _fp32_value(U_MARGIN)
FP32_GRAM_MARGIN = _fp32_value(GRAM_BOUND_MARGIN)
# The fixed-point S4 sum: each term is trunc(min(fp32(v²)·2^S4_FRACTION_BITS,
# S4_TERM_LIMIT)), and T + m² + (T >> S4_ROUND_SHIFT) bounds Σ v²·2^32 from above.
S4_FRACTION_BITS = 32
S4_TERM_LIMIT = 2.0**62
S4_ROUND_SHIFT = 22
# The fixed-point norm bound. A chunk of NORM_CHUNK values adds the integer terms
# ceil(x²·2^(NORM_BITS − 2e)), with e the frexp exponent of the chunk maximum, thus
# each term is at most 2^NORM_BITS. The schedule level moves each chunk sum to the
# exponent of the matrix maximum, NORM_SHIFT bits coarser, with a ceiling shift. A
# chunk sum is at most 2^52 and the matrix sum below 2^62.
NORM_CHUNK = 4096
NORM_BITS = 40
NORM_SHIFT = 10
NORM_TERM_CAP = 2.0 ** (NORM_BITS + 1)
# The fp64 norm of the default scaling: the lanes of the sum of the chunk sums of one
# matrix, and the rounds of the pairwise sum of a chunk and of the lanes.
NORM_LANES = 1024
CHUNK_ROUNDS = NORM_CHUNK.bit_length() - 1
LANE_ROUNDS = NORM_LANES.bit_length() - 1
# The split storage: X = X̂ + 2^-RESID_EXP·R̂ with R̂ in fp8 e4m3, and the fp8 copy
# B̂₈ = fp8(2^-FP8_DOWN_EXP·B̂) for the product with R̂. |R̂| <= 256 < 448.
RESID_EXP = 6
FP8_DOWN_EXP = 6
MIN_STEPS = 1
MAX_STEPS = 8

# The columns of the schedule row of one matrix (fp32): the exponents k0 and ka1
# (exact small integers), the two factors of 2^k0 and of 2^-kx of the last step,
# then STEP_FIELDS for each step.
SCHEDULE_FIELDS = (
    "k0",
    "ka1",
    "in_factor1",
    "in_factor2",
    "out_factor1",
    "out_factor2",
)
STEP_FIELDS = ("alpha1", "alpha2", "beta2", "alpha3", "beta3")
COEF_FIELDS = ("a", "b", "c", "envelope", "gain")
SC_K0 = tl.constexpr(SCHEDULE_FIELDS.index("k0"))
SC_KA1 = tl.constexpr(SCHEDULE_FIELDS.index("ka1"))
SC_IN = tl.constexpr(SCHEDULE_FIELDS.index("in_factor1"))
SC_OUT = tl.constexpr(SCHEDULE_FIELDS.index("out_factor1"))
SC_FIRST_STEP = tl.constexpr(len(SCHEDULE_FIELDS))
STEP_WIDTH = tl.constexpr(len(STEP_FIELDS))
ST_ALPHA1 = tl.constexpr(STEP_FIELDS.index("alpha1"))
ST_ALPHA2 = tl.constexpr(STEP_FIELDS.index("alpha2"))
ST_BETA2 = tl.constexpr(STEP_FIELDS.index("beta2"))
ST_ALPHA3 = tl.constexpr(STEP_FIELDS.index("alpha3"))
ST_BETA3 = tl.constexpr(STEP_FIELDS.index("beta3"))
COEF_WIDTH = tl.constexpr(len(COEF_FIELDS))
CF_A = tl.constexpr(COEF_FIELDS.index("a"))
CF_B = tl.constexpr(COEF_FIELDS.index("b"))
CF_C = tl.constexpr(COEF_FIELDS.index("c"))
CF_ENVELOPE = tl.constexpr(COEF_FIELDS.index("envelope"))
CF_GAIN = tl.constexpr(COEF_FIELDS.index("gain"))
# The same constants for the device code.
LIMIT = tl.constexpr(STORE_LIMIT_LOG2)
CLAMP = tl.constexpr(EXP_CLAMP)
D_ROUNDING_MARGIN = tl.constexpr(FP32_ROUNDING_MARGIN)
D_U_MARGIN = tl.constexpr(FP32_U_MARGIN)
D_GRAM_MARGIN = tl.constexpr(FP32_GRAM_MARGIN)
D_S4_BITS = tl.constexpr(S4_FRACTION_BITS)
D_S4_SCALE = tl.constexpr(float(2**S4_FRACTION_BITS))
D_S4_LIMIT = tl.constexpr(S4_TERM_LIMIT)
D_S4_SHIFT = tl.constexpr(S4_ROUND_SHIFT)
D_NORM_BITS = tl.constexpr(NORM_BITS)
D_NORM_SHIFT = tl.constexpr(NORM_SHIFT)
D_NORM_CAP = tl.constexpr(NORM_TERM_CAP)
D_NORM_LANES = tl.constexpr(NORM_LANES)
D_CHUNK_ROUNDS = tl.constexpr(CHUNK_ROUNDS)
D_LANE_ROUNDS = tl.constexpr(LANE_ROUNDS)


def schedule_width(steps: int) -> int:
    """Give the fp32 values of the schedule row of one matrix for ``steps`` steps."""
    return len(SCHEDULE_FIELDS) + len(STEP_FIELDS) * steps


@functools.lru_cache(maxsize=16)
def step_bounds(
    coeffs: Schedule, margin: float = ORTHO_MARGIN
) -> tuple[tuple[float, float], ...]:
    """Give (E_k, Γ_k) of each step k from the composition F_k of the first k steps.

    E_k = max |F_k(s)| and Γ_k = max |F_k(s)| / s for s in (0, 1/margin], the range
    of the largest singular value of the normalized input. A chain of bounds of one
    step each grows without limit, because the schedules contract only in a narrow
    band, thus the bound uses the composition. The evaluation is fp64 on 400000 linear
    and 2001 logarithmic points (from 1e-12), on the range widened by 0.1 %.

    Args:
        coeffs: The (a, b, c) of each step, as a tuple of tuples
        margin: The margin of the normalization

    Returns:
        One (E_k, Γ_k) pair for each step

    O(steps·points) host work, one time for each schedule (a cache of 16).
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
        envelope = float(values.abs().max())
        gain = float((values.abs() / points).max())
        bounds.append((envelope, gain))
    return tuple(bounds)


# ── Device: exponents ───────────────────────────────────────────────────────


@triton.jit
def pow2_f64(exponent):
    """Give 2^exponent in fp64 for an integer from -1022 to 1023, from the bits."""
    return ((exponent.to(tl.int64) + 1023) << 52).to(tl.float64, bitcast=True)


@triton.jit
def frexp_exponent(value):
    """Give the exponent e of frexp for an fp64 value: value = m·2^e, m in [0.5, 1).

    Zero, inf, NaN and a subnormal fp64 value give 0. The specification has the same
    rule.
    """
    biased = (value.to(tl.int64, bitcast=True) >> 52) & 0x7FF
    return tl.where((biased == 0) | (biased == 0x7FF), 0, biased - 1022)


@triton.jit
def store_exp(bound):
    """Give the exponent k with bound·2^k < 2^LIMIT, in ±CLAMP."""
    exponent = LIMIT - frexp_exponent(bound)
    return tl.minimum(tl.maximum(exponent, -CLAMP), CLAMP)


@triton.jit
def _store_factors(ptr, exponent):
    """Store f1 = 2^floor(e/2) and f2 = 2^(e - floor(e/2)) of 2^e at ptr and ptr + 1.

    Each factor is a normal fp32 value for |e| <= 252. The floor division is explicit,
    because the integer division of the device rounds toward zero.
    """
    half = tl.where(exponent >= 0, exponent // 2, -((1 - exponent) // 2))
    tl.store(ptr, pow2_f64(half).to(tl.float32))
    tl.store(ptr + 1, pow2_f64(exponent - half).to(tl.float32))


# ── Device: the norm bound and the schedule level ───────────────────────────


@triton.jit
def chunk_norm(values):
    """Give the maximum of |values| and the fixed-point sum of squares of one chunk.

    ``values`` is the fp32 vector of one chunk, zero past the end of the matrix. The
    maximum counts a NaN as 0. With e the frexp exponent of the maximum, the sum is
    Σ ceil(x²·2^(NORM_BITS − 2e)) in int64. x² is exact in fp64 and the power of two
    is exact, thus each term is exact, and the int64 sum has no order. A NaN or an inf
    term counts as 2^(NORM_BITS + 1).
    """
    magnitude = tl.abs(values)
    magnitude = tl.where(magnitude == magnitude, magnitude, 0.0)
    chunk_max = tl.max(magnitude, axis=0)
    exponent = frexp_exponent(chunk_max.to(tl.float64))
    wide = values.to(tl.float64)
    scaled = (wide * wide) * pow2_f64(D_NORM_BITS - 2 * exponent)
    terms = tl.where(scaled < D_NORM_CAP, tl.ceil(scaled), D_NORM_CAP)
    return chunk_max, tl.sum(terms.to(tl.int64), axis=0)


@triton.jit
def norm_bound(max_ptr, sum_ptr, chunks, BLOCK: tl.constexpr):
    """Give (the maximum of |G|, an upper bound of Σ G²) of one matrix from its chunks.

    ``max_ptr`` and ``sum_ptr`` point at the chunk maxima (fp32) and the chunk sums
    (int64) of the matrix. Each chunk sum moves from the exponent of its chunk to the
    exponent E of the matrix maximum with a ceiling shift, and the int64 total T gives
    T·2^(2E − NORM_BITS + NORM_SHIFT). Integer adds have no order, thus the bound does
    not depend on the grid or on the batch. O(chunks).
    """
    offsets = tl.arange(0, BLOCK)
    maxima = tl.zeros((BLOCK,), dtype=tl.float32)
    for first in range(0, chunks, BLOCK):
        index = first + offsets
        loaded = tl.load(max_ptr + index, mask=index < chunks, other=0.0)
        maxima = tl.maximum(maxima, loaded)
    matrix_max = tl.max(maxima, axis=0)
    matrix_exp = frexp_exponent(matrix_max.to(tl.float64))
    totals = tl.zeros((BLOCK,), dtype=tl.int64)
    for first in range(0, chunks, BLOCK):
        index = first + offsets
        valid = index < chunks
        chunk_max = tl.load(max_ptr + index, mask=valid, other=0.0)
        chunk_sum = tl.load(sum_ptr + index, mask=valid, other=0)
        chunk_exp = frexp_exponent(chunk_max.to(tl.float64))
        shift = 2 * (matrix_exp - chunk_exp) + D_NORM_SHIFT
        shift = tl.minimum(tl.maximum(shift, 0), 62).to(tl.int64)
        one = tl.full((BLOCK,), 1, tl.int64)
        totals += (chunk_sum + (one << shift) - 1) >> shift
    total = tl.sum(totals, axis=0)
    bound = total.to(tl.float64) * pow2_f64(2 * matrix_exp - D_NORM_BITS + D_NORM_SHIFT)
    return matrix_max, bound


@triton.jit
def schedule_matrix(row_ptr, s4_ptr, matrix_max, bound):
    """Store the input part of the schedule row of one matrix, and set its S4 sum to 0.

    k0 puts the maximum of |G| in [2^13, 2^14). ka1 bounds each entry of
    2^ka1·X̂ X̂ᵀ below 2^14, from ‖X̂‖_F² <= bound·2^(2·k0)·1.001. The row gets k0, ka1,
    the two factors of 2^k0 and α1 = 2^ka1 of step 1. The step-1 polynomial level
    writes the rest (:func:`s4_step1`, :func:`s4_rest`).
    """
    k0 = store_exp(matrix_max.to(tl.float64))
    ka1 = store_exp(bound * pow2_f64(2 * k0) * D_GRAM_MARGIN)
    tl.store(row_ptr + SC_K0, k0.to(tl.float32))
    tl.store(row_ptr + SC_KA1, ka1.to(tl.float32))
    _store_factors(row_ptr + SC_IN, k0)
    tl.store(row_ptr + SC_FIRST_STEP + ST_ALPHA1, pow2_f64(ka1).to(tl.float32))
    tl.store(s4_ptr, (k0 * 0).to(tl.int64))


# ── Device: the fp64 norm of the default scaling ────────────────────────────


@triton.jit
def pairwise_sum(values, ROUNDS: tl.constexpr):
    """Give the fp64 sum of a vector of 2^ROUNDS values, in pairs.

    Each round adds the values 2i and 2i + 1: one fp64 add of two values, which does
    not depend on the order of the two. Thus the sum has one sequence of roundings for
    each layout of the vector, and the specification does the same rounds.
    """
    for _ in tl.static_range(ROUNDS - 1):
        values = tl.sum(tl.reshape(values, (values.shape[0] // 2, 2)), axis=1)
    return tl.sum(values, axis=0)


@triton.jit
def default_chunk_norm(values):
    """Give the maximum of |values| and the fp64 sum of squares of one chunk.

    ``values`` is the fp32 vector of one chunk, zero past the end of the matrix. The
    maximum counts a NaN as 0. x² is exact in fp64, and :func:`pairwise_sum` adds the
    squares. A NaN or an inf gives a NaN or an inf sum.
    """
    magnitude = tl.abs(values)
    magnitude = tl.where(magnitude == magnitude, magnitude, 0.0)
    wide = values.to(tl.float64)
    return tl.max(magnitude, axis=0), pairwise_sum(wide * wide, D_CHUNK_ROUNDS)


@triton.jit
def default_schedule(
    row_ptr,
    max_ptr,
    sum_ptr,
    chunks,
    coef_ptr,
    margin,
    eps,
    STEPS: tl.constexpr,
):
    """Store the full schedule row of one matrix with the default scaling.

    ``max_ptr`` and ``sum_ptr`` point at the chunk maxima (fp32) and the chunk sums
    (fp64) of the matrix. Lane j of NORM_LANES lanes adds the chunk sums j,
    NORM_LANES + j and so on, in that sequence, and :func:`pairwise_sum` adds the
    lanes. Then k0 puts the maximum of |G| in [2^13, 2^14), N = sqrt(sum),
    s = 1 / (N·margin + eps) (0 if the denominator is not above 0), t = s·2^-k0 and
    u0 = N·s·1.0001. The row gets k0, the two factors of 2^k0, the five factors of
    each step (:func:`_store_steps`) and the factors of 2^-kx of the last step. The
    column ka1 stays unused. O(chunks).
    """
    offsets = tl.arange(0, D_NORM_LANES)
    maxima = tl.zeros((D_NORM_LANES,), dtype=tl.float32)
    lanes = tl.zeros((D_NORM_LANES,), dtype=tl.float64)
    for first in range(0, chunks, D_NORM_LANES):
        index = first + offsets
        valid = index < chunks
        maxima = tl.maximum(maxima, tl.load(max_ptr + index, mask=valid, other=0.0))
        lanes = lanes + tl.load(sum_ptr + index, mask=valid, other=0.0)
    k0 = store_exp(tl.max(maxima, axis=0).to(tl.float64))
    norm = tl.sqrt(pairwise_sum(lanes, D_LANE_ROUNDS))
    denominator = norm * margin + eps
    scale = tl.where(denominator > 0, 1.0 / denominator, 0.0)
    t = scale * pow2_f64(-k0)
    u0 = norm * scale * D_U_MARGIN
    tl.store(row_ptr + SC_K0, k0.to(tl.float32))
    _store_factors(row_ptr + SC_IN, k0)
    _store_steps(row_ptr, coef_ptr, k0, t, u0, STEPS, False)


# ── Device: S4 and the schedule of the steps ────────────────────────────────


@triton.jit
def s4_tile_part(accumulator, tile_row, tile_col, rows, alpha, BLOCK: tl.constexpr):
    """Give the int64 S4 part of one step-1 tile of X̂ X̂ᵀ, with v = alpha·acc.

    alpha = 2^ka1 is exact. The part is Σ w·trunc(min(fp32(v²)·2^32, 2^62)) over the
    entries of the tile, with w = 2 below the diagonal, 1 on it, and 0 above it and
    outside the matrix (also the rows that a pointer tile wraps). A NaN term counts as
    2^62. The terms are integers, thus the order of the adds does not matter.
    """
    offs_row = tile_row * BLOCK + tl.arange(0, BLOCK)
    offs_col = tile_col * BLOCK + tl.arange(0, BLOCK)
    value = accumulator * alpha
    square = value * value * D_S4_SCALE
    square = tl.where(square < D_S4_LIMIT, square, D_S4_LIMIT)
    inside = (offs_row[:, None] < rows) & (offs_col[None, :] < rows)
    square = tl.where(inside, square, 0.0)
    if tile_row != tile_col:
        part = 2 * tl.sum(tl.sum(square.to(tl.int64), axis=1), axis=0)
    else:
        below = offs_row[:, None] > offs_col[None, :]
        diagonal = offs_row[:, None] == offs_col[None, :]
        weight = tl.where(below, 2, tl.where(diagonal, 1, 0)).to(tl.int64)
        part = tl.sum(tl.sum(square.to(tl.int64) * weight, axis=1), axis=0)
    return part


@triton.jit
def s4_loads(row_ptr, s4_ptr, coef_ptr):
    """Give k0, ka1, the S4 sum, and b and c of step 1 of one matrix.

    The polynomial level issues these loads before its k loop, thus the loop hides
    their latency.
    """
    k0 = tl.load(row_ptr + SC_K0)
    ka1 = tl.load(row_ptr + SC_KA1)
    coef_b = tl.load(coef_ptr + CF_B)
    coef_c = tl.load(coef_ptr + CF_C)
    return k0, ka1, tl.load(s4_ptr), coef_b, coef_c


@triton.jit
def s4_step1(rows, k0_value, ka1_value, total, coef_b, coef_c, margin, eps):
    """Give S4 and the step-1 factors of one matrix in fp64.

    T_up = T + m² + (T >> 22) bounds Σ v²·2^32 from above: the truncation loses less
    than 1 for each term, and the fp32 square less than 2^-24 of each term.
    S4 = (T_up·2^-32·2^(-2·ka1))^¼·2^-k0, s = 1 / (S4·margin + eps) (0 if the
    denominator is not above 0), t = s·2^-k0 and u0 = S4·s·1.0001.

    Returns:
        (ka1, t, u0, α2, β2) with α2 = c·2^(kb − 2·ka1)·t⁴ and β2 = b·2^(kb − ka1)·t²
        in fp32
    """
    k0 = k0_value.to(tl.int32)
    ka1 = ka1_value.to(tl.int32)
    t_up = total + rows.to(tl.int64) * rows + (total >> D_S4_SHIFT)
    fourth = t_up.to(tl.float64) * pow2_f64(k0 * 0 - D_S4_BITS)
    s4 = tl.sqrt(tl.sqrt(fourth * pow2_f64(-2 * ka1))) * pow2_f64(-k0)
    denominator = s4 * margin + eps
    scale = tl.where(denominator > 0, 1.0 / denominator, 0.0)
    t = scale * pow2_f64(-k0)
    u0 = s4 * scale * D_U_MARGIN
    u2 = u0 * u0
    kb = store_exp(tl.abs(coef_b) * u2 + tl.abs(coef_c) * u2 * u2)
    t2 = t * t
    alpha2 = (coef_c * pow2_f64(kb - 2 * ka1) * t2 * t2).to(tl.float32)
    beta2 = (coef_b * pow2_f64(kb - ka1) * t2).to(tl.float32)
    return ka1, t, u0, alpha2, beta2


@triton.jit
def s4_rest(row_ptr, coef_ptr, ka1, t, u0, STEPS: tl.constexpr):
    """Store the schedule of the steps of one matrix after α1 of step 1 (robust).

    Tile 0 of the step-1 polynomial level runs it one time for each matrix
    (:func:`_store_steps` with S4).
    """
    _store_steps(row_ptr, coef_ptr, ka1, t, u0, STEPS, True)


@triton.jit
def _store_steps(row_ptr, coef_ptr, ka1, t, u0, STEPS: tl.constexpr, S4: tl.constexpr):
    """Store the five factors of each step of one matrix, and the output factors.

    For each step, with u the bound of X: u2 = u², B̄ = |b|·u2 + |c|·u2²,
    ū = min(E, Γ·u0)·1.05, ka = exp(u2), kb = exp(B̄), kx = exp(ū), and α1 = t²·2^ka,
    α2 = c·2^(kb − 2ka), β2 = b·2^(kb − ka), α3 = 2^(kx − kb)·t, β3 = a·2^kx·t. Then
    t = 2^-kx and u = ū. The row also gets the factors of 2^-kx of the last step.

    S4 (the robust scaling): step 1 has ka = ka1, its α1 is in the row already, and
    its α2 and β2 also carry t⁴ and t². Else (the default scaling) step 1 is as the
    other steps.
    """
    u = u0
    kx = ka1.to(tl.int64) * 0
    for step in range(STEPS):
        coef_row = coef_ptr + step * COEF_WIDTH
        coef_a = tl.load(coef_row + CF_A)
        coef_b = tl.load(coef_row + CF_B)
        coef_c = tl.load(coef_row + CF_C)
        envelope = tl.load(coef_row + CF_ENVELOPE)
        gain = tl.load(coef_row + CF_GAIN)
        u2 = u * u
        b_bound = tl.abs(coef_b) * u2 + tl.abs(coef_c) * u2 * u2
        u_next = tl.minimum(envelope, gain * u0) * D_ROUNDING_MARGIN
        kb = store_exp(b_bound)
        kx = store_exp(u_next)
        t2 = t * t
        step_row = row_ptr + SC_FIRST_STEP + step * STEP_WIDTH
        if S4:
            ka = tl.where(step == 0, ka1, store_exp(u2))
            if step > 0:
                tl.store(step_row + ST_ALPHA1, (t2 * pow2_f64(ka)).to(tl.float32))
            # Step 1 carries the input scale: t² and t⁴. A factor 1 is exact.
            carry = tl.where(step == 0, t2, 1.0)
            alpha2 = coef_c * pow2_f64(kb - 2 * ka) * carry * carry
            beta2 = coef_b * pow2_f64(kb - ka) * carry
        else:
            ka = store_exp(u2)
            tl.store(step_row + ST_ALPHA1, (t2 * pow2_f64(ka)).to(tl.float32))
            alpha2 = coef_c * pow2_f64(kb - 2 * ka)
            beta2 = coef_b * pow2_f64(kb - ka)
        tl.store(step_row + ST_ALPHA2, alpha2.to(tl.float32))
        tl.store(step_row + ST_BETA2, beta2.to(tl.float32))
        tl.store(step_row + ST_ALPHA3, (pow2_f64(kx - kb) * t).to(tl.float32))
        tl.store(step_row + ST_BETA3, (coef_a * pow2_f64(kx) * t).to(tl.float32))
        t = pow2_f64(-kx)
        u = u_next
    _store_factors(row_ptr + SC_OUT, -kx)


def coefficient_rows(coeffs: Schedule) -> list[float]:
    """Give the flat coefficient table of a schedule: COEF_FIELDS for each step.

    O(steps), after :func:`step_bounds`.
    """
    bounds = step_bounds(coeffs, ORTHO_MARGIN)
    rows: list[float] = []
    for (coef_a, coef_b, coef_c), (envelope, gain) in zip(coeffs, bounds, strict=True):
        rows += [coef_a, coef_b, coef_c, envelope, gain]
    return rows
