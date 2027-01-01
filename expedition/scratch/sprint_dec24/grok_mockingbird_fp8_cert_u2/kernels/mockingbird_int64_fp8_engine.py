"""Order-independent int64 squared-norm and 2-slice FP8 E4M3 reference.

CPU exact reference for the Mockingbird fp16 track
(``mb_ns_fp16.py``, ``mb_ns_fp16_spec.py``, ``mb_ns16_schedule.py``).
Bridges the robust chunk norm and the split storage
``X = Xhat + 2^{-6} Rhat`` into the kernels #126 / #128 mixed-radix int8 RNS
comparison. No GPU kernel is launched. No wall-clock speedup is claimed.

Run: ``python3 -I -B kernels/mockingbird_int64_fp8_engine.py``
"""

from __future__ import annotations

import hashlib
import json
import math
import random
import struct
from fractions import Fraction
from pathlib import Path
from typing import Callable, Iterable, Sequence

NORM_BITS = 40
NORM_CHUNK = 4096
NORM_SHIFT = 10
NORM_TERM_CAP = 1 << (NORM_BITS + 1)  # 2^41, NaN / inf term in the kernel
RESID_EXP = 6
INT64_MAX = (1 << 63) - 1
INT64_MOD = 1 << 64

ORTHO_MARGIN = 1.0125
ORTHO_EPS = 1e-7

# Published binary64 schedules from neon_raw/mb_schedules.py (CERT6/7/8).
CERT6_ROBUST: tuple[tuple[float, float, float], ...] = (
    (7.713836073304445, -18.109203234304683, 11.759928808987265),
    (4.029349049448734, -2.4637524419210606, 0.3865342951444445),
    (3.556790587371959, -2.160580051276173, 0.33647189659207244),
    (3.173214415783281, -2.2765431684502397, 0.44970147658080745),
    (2.2844073865321888, -1.6275101526617093, 0.40523811687249006),
    (1.8684713274709053, -1.224920369917123, 0.35674055037137486),
)
CERT7_ROBUST: tuple[tuple[float, float, float], ...] = (
    (7.986680462622052, -20.251095346319797, 14.676220699028363),
    (3.344618014864079, -1.540511686103452, 0.18220221483900878),
    (3.8629511851403593, -2.603742446933497, 0.45518263648502527),
    (3.849983457100523, -2.672825294193377, 0.5005569221457886),
    (2.525248473758981, -1.5526898063293293, 0.28521648487179274),
    (2.068376659326642, -1.4534949843582121, 0.4146836884265273),
    (1.8292270759381286, -1.1601877686883373, 0.3309486939107844),
)
CERT8_ROBUST: tuple[tuple[float, float, float], ...] = (
    (7.651539922531815, -18.74959251228371, 13.054330115853132),
    (3.6581813799544323, -2.0702141946091386, 0.3316085810326972),
    (3.6168065915961036, -2.060309375630617, 0.3009021299982196),
    (3.5733786025329626, -2.300604480426502, 0.4111326310600629),
    (3.0113795881931074, -2.1475231796611145, 0.43298736210537714),
    (2.1508875763873387, -1.5309467406168784, 0.4040281852252117),
    (1.8800772399162213, -1.2555972729334468, 0.3755311547092021),
    (1.875000046864436, -1.2500000521582957, 0.3750000052938605),
)
SCHEDULES = {
    "CERT6_ROBUST": CERT6_ROBUST,
    "CERT7_ROBUST": CERT7_ROBUST,
    "CERT8_ROBUST": CERT8_ROBUST,
}
QUINTIC = (Fraction(15, 8), Fraction(-10, 8), Fraction(3, 8))

# kernels #126: pairwise-coprime uint8-width channels. 256 does not fit in a
# signed int8, the residue does fit in uint8. Balanced digits avoid the
# ambiguous residue P/2 == -P/2.
MR_MODULI = (256, 255)
MR_P = 256 * 255  # 65280
MR_KMAX = MR_P // 2 - 1  # 32639
U8_P = 256
U8_KMAX = U8_P // 2 - 1  # 127

SEED = 20270101
N_TREES = 100
POLAR_N = 8
KAPPAS = (10, 100, 500, 1000)


def _require(cond: bool, message: str) -> None:
    if not cond:
        raise RuntimeError(message)


def f32(value: float) -> float:
    """Round a real to fp32 (IEEE round ties to even) and return it as float."""
    return struct.unpack("<f", struct.pack("<f", float(value)))[0]


def f32_to_fraction(value: float) -> Fraction:
    """Exact value of a finite fp32 number."""
    bits = struct.unpack("<I", struct.pack("<f", f32(value)))[0]
    sign = -1 if bits >> 31 else 1
    exp = (bits >> 23) & 0xFF
    frac = bits & 0x7FFFFF
    _require(exp != 0xFF, "f32_to_fraction got a non-finite")
    if exp == 0:
        return sign * Fraction(frac, 1 << 149)
    return sign * Fraction((1 << 23) | frac) * Fraction(2) ** (exp - 150)


def frexp_exponent(value: float) -> int:
    """Kernel frexp exponent: value = m * 2^e with m in [0.5, 1).

    Zero, inf, NaN and an fp64 subnormal return 0, matching
    ``mb_ns16_schedule.frexp_exponent``.
    """
    bits = struct.unpack("<Q", struct.pack("<d", float(value)))[0]
    biased = (bits >> 52) & 0x7FF
    if biased in (0, 0x7FF):
        return 0
    return biased - 1022


def _ordered_u32(value: float) -> int:
    bits = struct.unpack("<I", struct.pack("<f", f32(value)))[0]
    if bits & 0x80000000:
        return (~bits) & 0xFFFFFFFF
    return bits | 0x80000000


def _ordered_u64(value: float) -> int:
    bits = struct.unpack("<Q", struct.pack("<d", float(value)))[0]
    if bits & (1 << 63):
        return (~bits) & ((1 << 64) - 1)
    return bits | (1 << 63)


def ulp_span_f32(values: Sequence[float]) -> int:
    keys = [_ordered_u32(v) for v in values]
    return max(keys) - min(keys)


def ulp_distance_f64(left: float, right: float) -> int:
    return abs(_ordered_u64(left) - _ordered_u64(right))


def wrap_int64(total: int) -> int:
    total &= INT64_MOD - 1
    if total >= (1 << 63):
        total -= INT64_MOD
    return total


def add_int64(left: int, right: int) -> int:
    return wrap_int64(left + right)


def add_f32(left: float, right: float) -> float:
    return f32(f32(left) + f32(right))


def _round_to_ulp_exp(magnitude: float, ulp_exp: int) -> float:
    """Round a positive finite float to a multiple of 2^ulp_exp, ties to even."""
    if magnitude == 0.0:
        return 0.0
    mant, exp = math.frexp(magnitude)
    sig = int(mant * (1 << 53))
    _require(2**52 <= sig < (1 << 53), "significand out of range")
    # magnitude = sig * 2^{exp-53}. Number of ulps is sig * 2^{-shift}.
    shift = ulp_exp - (exp - 53)
    if shift <= 0:
        return magnitude
    drop = shift
    if drop >= 1024:
        return 0.0
    half = 1 << (drop - 1)
    base = sig >> drop
    rem = sig & ((1 << drop) - 1)
    if rem > half or (rem == half and (base & 1)):
        base += 1
    if base == 0:
        return 0.0
    return math.ldexp(float(base), ulp_exp)


def quantize_ieee(value: float, mant_bits: int, exp_bits: int) -> float:
    """Round to an IEEE binary format. Overflow becomes inf. Ties to even."""
    if math.isnan(value) or math.isinf(value):
        return value
    magnitude = abs(float(value))
    if magnitude == 0.0:
        return math.copysign(0.0, value)
    bias = (1 << (exp_bits - 1)) - 1
    min_unbiased = 1 - bias
    max_unbiased = bias
    mant, exp = math.frexp(magnitude)
    unbiased = exp - 1
    sub_ulp = min_unbiased - mant_bits
    if unbiased > max_unbiased:
        return math.copysign(math.inf, value)
    if unbiased < min_unbiased:
        quantized = _round_to_ulp_exp(magnitude, sub_ulp)
    else:
        quantized = _round_to_ulp_exp(magnitude, unbiased - mant_bits)
    max_finite = math.ldexp(2.0 - math.ldexp(1.0, -mant_bits), max_unbiased)
    if quantized > max_finite:
        return math.copysign(math.inf, value)
    return math.copysign(quantized, value)


def quantize_bf16(value: float) -> float:
    return quantize_ieee(value, 7, 8)


def quantize_fp16(value: float) -> float:
    return quantize_ieee(value, 10, 5)


def add_bf16(left: float, right: float) -> float:
    return quantize_bf16(quantize_bf16(left) + quantize_bf16(right))


# --- E4M3FN -----------------------------------------------------------------


def _e4m3_table() -> list[tuple[Fraction, int]]:
    """Nonnegative finite E4M3FN codepoints as (value, mantissa), mantissa even bit."""
    table: list[tuple[Fraction, int]] = [(Fraction(0), 0)]
    for mant in range(1, 8):
        table.append((Fraction(mant, 512), mant))
    for exp in range(1, 16):
        limit = 7 if exp == 15 else 8
        for mant in range(limit):
            table.append((Fraction(8 + mant) * Fraction(2) ** (exp - 10), mant))
    return table


E4M3_POS = _e4m3_table()
E4M3_MAX = E4M3_POS[-1][0]
_require(E4M3_MAX == 448, "E4M3 max finite must be 448")


def quantize_e4m3_fraction(value: Fraction) -> Fraction:
    """E4M3FN round ties to even, then saturate at ±448 (mockingbird ``_fp8``)."""
    sign = 1
    if value < 0:
        sign = -1
        value = -value
    if value >= E4M3_MAX:
        return sign * E4M3_MAX
    lo = 0
    hi = len(E4M3_POS) - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if E4M3_POS[mid][0] <= value:
            lo = mid
        else:
            hi = mid - 1
    if E4M3_POS[lo][0] == value:
        return sign * value
    left, left_m = E4M3_POS[lo]
    right, right_m = E4M3_POS[lo + 1]
    midpoint = (left + right) / 2
    if value < midpoint or (value == midpoint and left_m % 2 == 0):
        return sign * left
    return sign * right


def _float_to_fraction(value: float) -> Fraction:
    """Exact Fraction of a finite binary64 value."""
    if value == 0.0:
        return Fraction(0)
    bits = struct.unpack("<Q", struct.pack("<d", float(value)))[0]
    sign = -1 if bits >> 63 else 1
    exp = (bits >> 52) & 0x7FF
    frac = bits & ((1 << 52) - 1)
    _require(exp != 0x7FF, "float_to_fraction got a non-finite")
    if exp == 0:
        return sign * Fraction(frac, 1 << 1074)
    return sign * Fraction((1 << 52) | frac) * Fraction(2) ** (exp - 1075)


def quantize_e4m3(value: float) -> float:
    if math.isnan(value):
        return value
    if math.isinf(value):
        return math.copysign(448.0, value)
    return float(quantize_e4m3_fraction(_float_to_fraction(value)))


def two_slice_fraction(value: Fraction, primary: Callable[[Fraction], Fraction]) -> Fraction:
    """``q2(x) = q1(x) + 2^{-6} q1(2^6 (x - q1(x)))``."""
    hat = primary(value)
    residual = primary((value - hat) * (1 << RESID_EXP))
    return hat + residual * Fraction(1, 1 << RESID_EXP)


def quantize_two_slice_fraction(value: Fraction) -> Fraction:
    return two_slice_fraction(value, quantize_e4m3_fraction)


def quantize_two_slice(value: float) -> float:
    if math.isnan(value):
        return value
    if math.isinf(value):
        # Primary saturates, residual of an infinite gap saturates, reconstruction is finite.
        return math.copysign(float(quantize_two_slice_fraction(E4M3_MAX * 2)), value)
    return float(quantize_two_slice_fraction(_float_to_fraction(value)))


def quantize_fp16_e4m3(value: float) -> float:
    """Production Mockingbird split: fp16 primary, E4M3 residual, scale 2^{-6}."""
    if math.isnan(value) or math.isinf(value):
        return value
    primary = quantize_fp16(value)
    if math.isinf(primary):
        return primary
    residual = quantize_e4m3((value - primary) * (1 << RESID_EXP))
    return primary + residual * (2.0 ** -RESID_EXP)


# --- mixed-radix uint8 RNS (kernels #126 aligned contract) ------------------


def _crt_balanced(residues: Sequence[int], moduli: Sequence[int]) -> int:
    modulus = 1
    for prime in moduli:
        modulus *= prime
    total = 0
    for residue, prime in zip(residues, moduli):
        cofactor = modulus // prime
        total += (int(residue) % prime) * cofactor * pow(cofactor % prime, -1, prime)
    value = total % modulus
    if value > modulus // 2:
        value -= modulus
    return value


def rns_encode(magnitude_digit: int, moduli: Sequence[int] = MR_MODULI) -> tuple[int, ...]:
    return tuple(int(magnitude_digit) % prime for prime in moduli)


def quantize_aligned_rns(
    value: float,
    frexp_exp: int,
    *,
    k_max: int = MR_KMAX,
    moduli: Sequence[int] = MR_MODULI,
) -> float:
    """Exponent-aligned mixed-radix quantizer.

    Shared frexp exponent ``e`` (kernel convention). The signed digit ``k`` lies
    in ``[-k_max, k_max]`` so the two residues reconstruct a unique balanced
    representative (the ambiguous ``P/2`` class is excluded). The grid covers
    ``[-2^e, 2^e]`` exactly at the endpoints ``±k_max``.
    """
    if math.isnan(value) or math.isinf(value):
        return value
    if value == 0.0 or frexp_exp == 0 and value == 0.0:
        return math.copysign(0.0, value)
    # unit = 2^e / k_max. k = round_ties_even(value / unit).
    # value / unit = value * k_max * 2^{-e}
    scaled = math.ldexp(value, -frexp_exp) * k_max
    digit = int(math.floor(abs(scaled) + 0.5))
    # ties: .5 lands on n+0.5; math.floor(n+0.5+0.5)=n+1 always. Correct ties to even.
    nearest = math.floor(abs(scaled))
    frac = abs(scaled) - nearest
    if frac > 0.5 or (frac == 0.5 and (nearest & 1)):
        nearest += 1
    digit = nearest
    if digit > k_max:
        digit = k_max
    if math.copysign(1.0, value) < 0:
        digit = -digit
    residues = rns_encode(digit, moduli)
    restored = _crt_balanced(residues, moduli)
    _require(restored == digit, "RNS digit failed to round-trip")
    return math.ldexp(restored / k_max, frexp_exp)


def rns_abs_half_step(frexp_exp: int, k_max: int = MR_KMAX) -> Fraction:
    """Exact half-step. Grid unit is 2^e / k_max, so the rounding radius is half of that."""
    return Fraction(2) ** (frexp_exp - 1) / k_max


# --- int64 chunk norm -------------------------------------------------------


def _largest_fp32_in_frexp_binade(frexp_exp: int) -> float:
    biased = frexp_exp + 126
    _require(1 <= biased <= 254, "binade is outside the fp32 normals")
    bits = (biased << 23) | ((1 << 23) - 1)
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def max_finite_term() -> int:
    """Largest ``ceil(x^2 * 2^{B-2e})`` over finite fp32 ``x`` and the frexp exponent of ``|x|``.

    The largest fp32 in the binade ``[2^{e-1}, 2^e)`` is ``(2 - 2^{-23}) 2^{e-1}``.
    Its scaled square is ``2^{40} - 2^{17} + 2^{-8}``, whose ceiling is
    ``2^{40} - 2^{17} + 1``. Every smaller finite input ceilings to at most this.
    """
    value = _largest_fp32_in_frexp_binade(1)
    _require(frexp_exponent(value) == 1, "constructed max is in the wrong binade")
    scaled = f32_to_fraction(value) ** 2 * Fraction(2) ** (NORM_BITS - 2)
    term = -(-scaled.numerator // scaled.denominator)
    closed = (1 << NORM_BITS) - (1 << 17) + 1
    _require(term == closed, "closed form of the max ceiling term does not match")
    return term


def chunk_terms(values: Sequence[float]) -> tuple[int, list[int]]:
    """Integer ceiling terms of one chunk, kernel ``chunk_norm`` rule.

    Inputs are rounded to fp32. The chunk maximum ignores NaN (counts it as 0).
    A non-finite value contributes ``NORM_TERM_CAP`` and does not raise the maximum.
    """
    finite_abs: list[float] = []
    prepared: list[float | None] = []
    for raw in values:
        number = float(raw)
        if math.isnan(number) or math.isinf(number):
            prepared.append(None)
            continue
        number = f32(number)
        prepared.append(number)
        finite_abs.append(abs(number))
    chunk_max = max(finite_abs) if finite_abs else 0.0
    exponent = frexp_exponent(chunk_max) if chunk_max != 0.0 else 0
    terms: list[int] = []
    for number in prepared:
        if number is None:
            terms.append(NORM_TERM_CAP)
            continue
        if number == 0.0:
            terms.append(0)
            continue
        scaled = f32_to_fraction(number) ** 2 * Fraction(2) ** (NORM_BITS - 2 * exponent)
        if scaled >= NORM_TERM_CAP:
            terms.append(NORM_TERM_CAP)
        else:
            terms.append(-(-scaled.numerator // scaled.denominator))
    return exponent, terms


def chunk_norm(values: Sequence[float]) -> dict[str, int]:
    """Order-independent int64 ceiling sum of one chunk, plus the mathematical sum."""
    exponent, terms = chunk_terms(values)
    mathematical = sum(terms)
    return {
        "frexp_exponent": exponent,
        "n": len(terms),
        "mathematical_sum": mathematical,
        "int64_sum": wrap_int64(mathematical),
        "overflow": int(mathematical > INT64_MAX),
    }


def n_max_int64() -> dict[str, int]:
    """Exact overflow-free lengths for the int64 ceiling accumulator.

    ``N_max`` is the longest vector of finite fp32 values whose ceiling terms
    fit in a single signed int64 for every input. It is realized by repeating
    the maximum term. ``N_max_shifted`` is the same statement for the kernel
    ``norm_bound`` accumulator, which ceiling-shifts every chunk of 4096 by at
    least ``NORM_SHIFT`` bits before the int64 total.
    """
    term = max_finite_term()
    n_flat = INT64_MAX // term
    _require(n_flat * term <= INT64_MAX < (n_flat + 1) * term, "flat N_max check failed")
    full = NORM_CHUNK * term
    _require(full <= INT64_MAX, "one adversarial chunk already overflows int64")
    contrib = (full + (1 << NORM_SHIFT) - 1) >> NORM_SHIFT
    q, room = divmod(INT64_MAX, contrib)
    # Largest partial chunk that still fits in the leftover room.
    lo, hi = 0, NORM_CHUNK - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ((mid * term + (1 << NORM_SHIFT) - 1) >> NORM_SHIFT) <= room:
            lo = mid
        else:
            hi = mid - 1
    partial = lo
    partial_contrib = (partial * term + (1 << NORM_SHIFT) - 1) >> NORM_SHIFT
    _require(q * contrib + partial_contrib <= INT64_MAX, "shifted total overflows")
    if partial + 1 < NORM_CHUNK:
        nxt = ((partial + 1) * term + (1 << NORM_SHIFT) - 1) >> NORM_SHIFT
        _require(q * contrib + nxt > INT64_MAX, "a longer partial chunk still fits")
    cap62 = (1 << 62) - 1
    q62, room62 = divmod(cap62, contrib)
    lo, hi = 0, NORM_CHUNK - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ((mid * term + (1 << NORM_SHIFT) - 1) >> NORM_SHIFT) <= room62:
            lo = mid
        else:
            hi = mid - 1
    return {
        "term_max": term,
        "N_max": n_flat,
        "N_max_shifted": q * NORM_CHUNK + partial,
        "shifted_full_chunks": q,
        "shifted_partial": partial,
        "chunk_sum_max": full,
        "shifted_chunk_max": contrib,
        "N_max_below_2_62": q62 * NORM_CHUNK + lo,
        "N_max_nan_cap": INT64_MAX // NORM_TERM_CAP,
    }


def ceiling_sandwich(values: Sequence[float]) -> dict[str, str]:
    """Check ``sum x^2 <= 2^{-(B-2e)} sum ceil(...) < sum x^2 + N 2^{-(B-2e)}``."""
    finite = [f32(v) for v in values if math.isfinite(float(v))]
    _require(finite, "sandwich needs a finite value")
    exponent, terms = chunk_terms(finite)
    scale = Fraction(2) ** (NORM_BITS - 2 * exponent)
    sum_sq = sum((f32_to_fraction(v) ** 2 for v in finite), Fraction(0))
    lifted = Fraction(sum(terms), 1) / scale
    gap = Fraction(len(finite), 1) / scale
    _require(sum_sq <= lifted < sum_sq + gap, "ceiling sandwich failed")
    return {
        "frexp_exponent": str(exponent),
        "sum_squares": str(sum_sq),
        "lifted": str(lifted),
        "gap_bound": str(gap),
        "holds": "1",
    }


# --- reduction trees --------------------------------------------------------


def _random_tree_sum(items: list, op: Callable, rng: random.Random):
    pool = list(items)
    rng.shuffle(pool)
    while len(pool) > 1:
        left = pool.pop(rng.randrange(len(pool)))
        right = pool.pop(rng.randrange(len(pool)))
        pool.append(op(left, right))
    return pool[0]


def reduction_variance(values: Sequence[float], trees: int, seed: int) -> dict[str, int]:
    """100 random binary trees. int64 span must be 0. fp32 and bf16 spans are measured."""
    exponent, terms = chunk_terms(values)
    squares_f32 = []
    squares_bf16 = []
    for raw in values:
        number = f32(raw) if math.isfinite(float(raw)) else 0.0
        square = float(number) * float(number)
        squares_f32.append(f32(square))
        squares_bf16.append(quantize_bf16(square))
    exact_terms = sum(terms)
    int_results = []
    f32_results = []
    bf16_results = []
    for index in range(trees):
        rng = random.Random(seed + index)
        int_results.append(_random_tree_sum(terms, add_int64, rng))
        rng = random.Random(seed + index)
        f32_results.append(_random_tree_sum(squares_f32, add_f32, rng))
        rng = random.Random(seed + index)
        bf16_results.append(_random_tree_sum(squares_bf16, add_bf16, rng))
    # Canonical orders of the fp32 witness are recorded separately by the caller.
    return {
        "n": len(values),
        "trees": trees,
        "frexp_exponent": exponent,
        "int64_exact_sum": exact_terms,
        "int64_distinct": len(set(int_results)),
        "int64_ulp_span": 0 if len(set(int_results)) == 1 else max(int_results) - min(int_results),
        "int64_matches_exact_mod_2_64": int(all(v == wrap_int64(exact_terms) for v in int_results)),
        "fp32_distinct": len(set(f32_results)),
        "fp32_ulp_span": ulp_span_f32(f32_results),
        "bf16_distinct": len(set(bf16_results)),
        "bf16_ulp_span": ulp_span_f32(bf16_results),
    }


def fp32_order_witness() -> dict[str, int | float]:
    """Four squares where a left fold and a right fold differ by 2 fp32 ULPs.

    ``(2^{20})^2 = 2^{40}`` and three copies of ``256^2 = 2^{16}``. Half an ulp at
    ``2^{40}`` is ``2^{16}``. Adding the small squares one at a time into ``2^{40}``
    is a tie that stays put (the fp32 significand of ``2^{40}`` is even). Adding
    them together first yields ``3 * 2^{16}``, and ``2^{40} + 1.5 ulp`` rounds up
    by 2 ulps.
    """
    big = f32(2.0**20)
    small = f32(256.0)
    values = [big, small, small, small]
    squares = [f32(v * v) for v in values]
    small_first = squares[1]
    for extra in squares[2:]:
        small_first = add_f32(small_first, extra)
    small_first = add_f32(small_first, squares[0])
    big_first = squares[0]
    for extra in squares[1:]:
        big_first = add_f32(big_first, extra)
    span = ulp_span_f32([small_first, big_first])
    _require(span == 2, f"fp32 witness span {span} != 2")
    _require(small_first != big_first, "fp32 witness orders matched")
    tree = reduction_variance(values, N_TREES, SEED)
    _require(tree["int64_ulp_span"] == 0, "int64 witness was order-dependent")
    _require(tree["fp32_ulp_span"] > 0, "random fp32 trees did not diverge on the witness")
    return {
        "fp32_canonical_ulp_span": span,
        "fp32_small_first": small_first,
        "fp32_big_first": big_first,
        "int64_ulp_span": int(tree["int64_ulp_span"]),
        "fp32_random_tree_ulp_span": int(tree["fp32_ulp_span"]),
        "bf16_random_tree_ulp_span": int(tree["bf16_ulp_span"]),
        "int64_distinct": int(tree["int64_distinct"]),
    }


# --- worst-case quantizer errors --------------------------------------------


def _max_e4m3_abs_error(radius: Fraction) -> Fraction:
    """Exact max ``|y - q1(y)|`` for ``y`` in ``[-radius, radius]``."""
    if radius < 0:
        raise ValueError("radius")
    best = Fraction(0)
    points = [item[0] for item in E4M3_POS]
    # Error of a nearest-even quantizer is maximized at midpoints and, past the
    # last finite codepoint, at the far endpoint (saturation).
    for left, right in zip(points, points[1:]):
        midpoint = (left + right) / 2
        if midpoint <= radius:
            best = max(best, abs(midpoint - quantize_e4m3_fraction(midpoint)))
    if radius > E4M3_MAX:
        best = max(best, radius - E4M3_MAX)
    # Clip: if the radius lands inside a cell, the endpoint error is linear and
    # dominated by a midpoint or by the saturation endpoint already checked,
    # except when the cell contains no midpoint of a coarser gap. The endpoint
    # itself is a codepoint (error 0) or a non-grid point.
    endpoint_error = abs(radius - quantize_e4m3_fraction(min(radius, E4M3_MAX * 2)))
    if radius <= E4M3_MAX:
        endpoint_error = abs(radius - quantize_e4m3_fraction(radius))
    best = max(best, endpoint_error)
    return best


def prove_two_slice_on_unit_interval() -> dict[str, str]:
    """Exact worst case of the E4M3 2-slice on ``[1/2, 1]`` is ``2^{-10}``.

    On this interval every E4M3 cell has width ``2^{-4}``, so
    ``|x - q1(x)| <= 2^{-5}``. Then ``|y| = |2^6 (x-q1(x))| <= 2``, and on
    ``[-2, 2]`` the E4M3 absolute error is at most half an ulp of ``[1, 2)``,
    which is ``2^{-4}``. Therefore ``|x - q2(x)| <= 2^{-10}``. The midpoint
    witness ``529/1024`` meets the bound.
    """
    half_primary = Fraction(1, 32)  # 2^{-5}
    radius = half_primary * (1 << RESID_EXP)
    _require(radius == 2, "residual radius is not 2")
    residual_err = _max_e4m3_abs_error(radius)
    _require(residual_err == Fraction(1, 16), f"residual error {residual_err} != 2^{{-4}}")
    bound = residual_err / (1 << RESID_EXP)
    _require(bound == Fraction(1, 1024), "2-slice bound is not 2^{-10}")
    witness = Fraction(529, 1024)
    _require(Fraction(1, 2) <= witness <= 1, "witness left the interval")
    got = abs(witness - quantize_two_slice_fraction(witness))
    _require(got == bound, "witness does not attain 2^{-10}")
    # Every binade cell of [1/2, 1] has the same absolute width, including the
    # last gap 15/16 .. 1. Confirm the codepoint spacing.
    unit_points = [value for value, _mant in E4M3_POS if Fraction(1, 2) <= value <= 1]
    gaps = [b - a for a, b in zip(unit_points, unit_points[1:])]
    _require(unit_points[0] == Fraction(1, 2) and unit_points[-1] == 1, "endpoints missing")
    _require(all(gap == Fraction(1, 16) for gap in gaps), "unit-interval E4M3 spacing is not 2^{-4}")
    return {
        "interval": "[1/2, 1]",
        "max_abs_error": "1/1024",
        "witness": "529/1024",
        "attained": "1",
        "bf16_half_ulp": "1/512",
        "beats_bf16": "1",
    }


def _ieee_half_ulp(mant_bits: int, lo: Fraction, hi: Fraction) -> Fraction:
    """Largest half-ulp of a binary format on a positive normal interval."""
    best = Fraction(0)
    # Walk dyadic binades that meet [lo, hi].
    exp = -32
    while Fraction(2) ** exp <= hi:
        left = Fraction(2) ** exp
        right = left * 2
        if right > lo and left < hi:
            # ulp = 2^{exp - mant_bits}; half = 2^{exp - mant_bits - 1}
            half = Fraction(2) ** (exp - mant_bits - 1)
            best = max(best, half)
        exp += 1
        if exp > 40:
            break
    return best


def quantizer_error_table() -> dict[str, dict[str, str]]:
    """Exact worst-case absolute errors. Full range is the E4M3 window ``(0, 448]``."""
    unit = prove_two_slice_on_unit_interval()
    # 2-slice across E4M3 binades. Achievable residual radius is 64 * half-ulp,
    # clipped for the top cell because the domain stops at 448.
    binade_errors: list[Fraction] = []
    exp = -9  # subnormal ulp region through the top binade
    while exp <= 8:
        left = Fraction(2) ** exp
        if left > 448:
            break
        half = Fraction(2) ** (exp - 4)  # E4M3 half-ulp on [2^exp, 2^{exp+1})
        # Top binade is clipped at 448 = 1.75 * 2^8, half-gap still 16.
        radius = half * (1 << RESID_EXP)
        if left >= 256:
            radius = Fraction(16) * (1 << RESID_EXP)  # gap 416..448
        err = _max_e4m3_abs_error(radius) / (1 << RESID_EXP)
        binade_errors.append(err)
        exp += 1
    two_slice_full = max(binade_errors)
    # fp16 primary + E4M3 residual, same per-binade argument.
    fp16_errors: list[Fraction] = []
    exp = -14
    while exp <= 8:
        half = Fraction(2) ** (exp - 11)  # fp16 half-ulp
        if exp >= 8:
            # [256, 512) fp16 ulp is 2^{-2}; domain clips at 448 but the local ulp stays.
            half = Fraction(1, 8)
        radius = half * (1 << RESID_EXP)
        err = _max_e4m3_abs_error(radius) / (1 << RESID_EXP)
        fp16_errors.append(err)
        exp += 1
    e_at_one = frexp_exponent(1.0)
    _require(e_at_one == 1, "frexp(1) is not 1")
    mr_unit = rns_abs_half_step(e_at_one, MR_KMAX)
    u8_unit = rns_abs_half_step(e_at_one, U8_KMAX)
    # Shared exponent of the whole E4M3 window: frexp(448) = 9, half-step 2^8 / k_max.
    e_window = frexp_exponent(448.0)
    _require(e_window == 9, "frexp(448) is not 9")
    mr_window = rns_abs_half_step(e_window, MR_KMAX)
    table = {
        "e4m3": {
            "bits": "8",
            "unit_interval_abs": "1/32",
            "full_window_abs": "16",
            "note": "half-ulp 2^{-5} on [1/2, 1]; half-ulp 16 on [256, 448]",
        },
        "bf16": {
            "bits": "16",
            "unit_interval_abs": "1/512",
            "full_window_abs": "1",
            "note": "half-ulp 2^{-9} on [1/2, 1]; half-ulp 1 on [256, 512)",
        },
        "fp16": {
            "bits": "16",
            "unit_interval_abs": "1/4096",
            "full_window_abs": "1/8",
            "note": "half-ulp 2^{-12} on [1/2, 1]; half-ulp 1/8 on [256, 512)",
        },
        "e4m3_2slice": {
            "bits": "16",
            "unit_interval_abs": unit["max_abs_error"],
            "unit_interval_witness": unit["witness"],
            "full_window_abs": str(two_slice_full),
            "note": "X = q1(X) + 2^{-6} q1(2^6 (X-q1(X))); unit bound is exact and attained",
        },
        "fp16_e4m3": {
            "bits": "24",
            "unit_interval_abs": "1/65536",
            "full_window_abs": str(max(fp16_errors)),
            "note": "Mockingbird production split, fp16 primary and E4M3 residual",
        },
        "u8_mod256_aligned": {
            "bits": "8",
            "unit_interval_abs": str(u8_unit),
            "full_window_abs": str(rns_abs_half_step(e_window, U8_KMAX)),
            "shared_exponent_unit_interval": "1",
            "note": "one uint8 channel, exponent aligned to frexp(max)",
        },
        "mr_uint8_256_255": {
            "bits": "16",
            "unit_interval_abs": str(mr_unit),
            "full_window_abs_one_shared_exponent": str(mr_window),
            "moduli": "256,255",
            "k_max": str(MR_KMAX),
            "note": "kernels #126 aligned CRT digits; one shared exponent over [0, 448] is the coarser figure",
        },
    }
    # Attainment checks for the closed forms.
    top_witness = Fraction(432)
    top_err = abs(top_witness - quantize_two_slice_fraction(top_witness))
    _require(top_err == 9, f"2-slice top witness error {top_err}")
    _require(two_slice_full == 9, f"2-slice full-window max {two_slice_full}")
    _require(max(fp16_errors) == Fraction(1, 256), f"fp16+e4m3 full-window max {max(fp16_errors)}")
    bf16_witness = 0.5 + 2.0**-9
    bf16_err = abs(bf16_witness - quantize_bf16(bf16_witness))
    _require(bf16_err == 2.0**-9, f"bf16 unit witness error {bf16_err}")
    fp16_witness = 0.5 + 2.0**-12
    fp16_err = abs(fp16_witness - quantize_fp16(fp16_witness))
    _require(fp16_err == 2.0**-12, f"fp16 unit witness error {fp16_err}")
    e4_witness = 0.5 + 2.0**-5
    e4_err = abs(_float_to_fraction(e4_witness) - quantize_e4m3_fraction(_float_to_fraction(e4_witness)))
    # 0.53125 is the exact tie between 0.5 and 0.5625; 0.5 has even mantissa.
    _require(e4_err == Fraction(1, 32), f"e4m3 unit witness error {e4_err}")
    split16_witness = Fraction(1, 2) + Fraction(1, 1 << 16)
    # fp16 half-ulp is 2^{-12}; this witness is inside the cell of 1/2 and asks the residual for y = 2^{-10}.
    primary = quantize_fp16(float(split16_witness))
    _require(primary == 0.5, "fp16 primary of the 2^{-16} witness moved")
    got16 = abs(float(split16_witness) - quantize_fp16_e4m3(float(split16_witness)))
    _require(abs(got16 - 2.0**-16) < 2.0**-40, f"fp16+e4m3 witness error {got16}")
    _require(two_slice_full >= Fraction(1, 1024), "full-range 2-slice undercut the unit bound")
    return table


# --- polar factor -----------------------------------------------------------


def _matmul(left: list[list[float]], right: list[list[float]]) -> list[list[float]]:
    rows = len(left)
    inner = len(right)
    cols = len(right[0])
    out = [[0.0] * cols for _ in range(rows)]
    for i in range(rows):
        for t in range(inner):
            scale = left[i][t]
            if scale == 0.0:
                continue
            src = right[t]
            dst = out[i]
            for j in range(cols):
                dst[j] += scale * src[j]
    return out


def _transpose(matrix: list[list[float]]) -> list[list[float]]:
    return [list(col) for col in zip(*matrix)]


def _add(left: list[list[float]], right: list[list[float]]) -> list[list[float]]:
    return [[a + b for a, b in zip(u, v)] for u, v in zip(left, right)]


def _scale(matrix: list[list[float]], factor: float) -> list[list[float]]:
    return [[factor * value for value in row] for row in matrix]


def _mgs(columns: list[list[float]]) -> list[list[float]]:
    n = len(columns)
    q = [[0.0] * n for _ in range(n)]
    for j in range(n):
        vec = columns[j][:]
        for i in range(j):
            dot = sum(q[r][i] * vec[r] for r in range(n))
            for r in range(n):
                vec[r] -= dot * q[r][i]
        norm = math.sqrt(sum(value * value for value in vec))
        _require(norm > 0.0, "Gram-Schmidt hit a zero column")
        for r in range(n):
            q[r][j] = vec[r] / norm
    return q


def _jacobi_eigs(matrix: list[list[float]]) -> tuple[list[float], float]:
    n = len(matrix)
    work = [row[:] for row in matrix]
    off = 0.0
    for _sweep in range(80):
        off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off += abs(work[p][q])
        if off == 0.0:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = work[p][q]
                if apq == 0.0:
                    continue
                app = work[p][p]
                aqq = work[q][q]
                tau = (aqq - app) / (2.0 * apq)
                root = math.sqrt(1.0 + tau * tau)
                tan = 1.0 / (tau + root) if tau >= 0.0 else -1.0 / (-tau + root)
                cosine = 1.0 / math.sqrt(1.0 + tan * tan)
                sine = tan * cosine
                for k in range(n):
                    if k == p or k == q:
                        continue
                    aik = work[k][p]
                    ajk = work[k][q]
                    work[k][p] = work[p][k] = cosine * aik - sine * ajk
                    work[k][q] = work[q][k] = sine * aik + cosine * ajk
                work[p][p] = cosine * cosine * app - 2.0 * sine * cosine * apq + sine * sine * aqq
                work[q][q] = sine * sine * app + 2.0 * sine * cosine * apq + cosine * cosine * aqq
                work[p][q] = work[q][p] = 0.0
    return [work[i][i] for i in range(n)], off


def spectral_norm_symmetric(matrix: list[list[float]]) -> float:
    eigs, off = _jacobi_eigs(matrix)
    _require(off <= 1e-8, f"Jacobi off-diagonal residual {off}")
    fro = math.sqrt(sum(value * value for row in matrix for value in row))
    spec = max(abs(value) for value in eigs)
    _require(spec <= fro * (1.0 + 1e-6) + 1e-9, "spectral norm exceeded Frobenius")
    return spec


def ortho_defect(matrix: list[list[float]]) -> float:
    gram = _matmul(_transpose(matrix), matrix)
    n = len(gram)
    # X^T X is symmetric in exact arithmetic. Average the two triangles so the
    # fp64 product is a symmetric matrix before Jacobi.
    centered = []
    for i in range(n):
        row = []
        for j in range(n):
            sym = 0.5 * (gram[i][j] + gram[j][i])
            row.append(sym - (1.0 if i == j else 0.0))
        centered.append(row)
    return spectral_norm_symmetric(centered)


def _quant_scalar(value: float, kind: str, shared_exp: int) -> float:
    if kind == "fp64":
        return value
    if kind == "e4m3":
        return quantize_e4m3(value)
    if kind == "e4m3_2slice":
        return quantize_two_slice(value)
    if kind == "bf16":
        return quantize_bf16(value)
    if kind == "fp16":
        return quantize_fp16(value)
    if kind == "fp16_e4m3":
        return quantize_fp16_e4m3(value)
    if kind == "u8_256":
        exp = frexp_exponent(value) if value != 0.0 else shared_exp
        return quantize_aligned_rns(value, exp, k_max=U8_KMAX, moduli=(U8_P,))
    if kind == "mr_shared":
        return quantize_aligned_rns(value, shared_exp, k_max=MR_KMAX, moduli=MR_MODULI)
    if kind == "mr_aligned":
        exp = frexp_exponent(value) if value != 0.0 else shared_exp
        return quantize_aligned_rns(value, exp, k_max=MR_KMAX, moduli=MR_MODULI)
    raise ValueError(kind)


def quantize_matrix(matrix: list[list[float]], kind: str) -> list[list[float]]:
    if kind == "fp64":
        return matrix
    peak = max(abs(value) for row in matrix for value in row)
    shared = frexp_exponent(peak) if peak != 0.0 else 0
    return [[_quant_scalar(value, kind, shared) for value in row] for row in matrix]


def synthesize_matrix(n: int, kappa: float, rng: random.Random) -> tuple[list[list[float]], list[float]]:
    def draw() -> list[list[float]]:
        return [[rng.uniform(-1.0, 1.0) for _ in range(n)] for _ in range(n)]

    def columns(raw: list[list[float]]) -> list[list[float]]:
        return [[raw[r][c] for r in range(n)] for c in range(n)]

    left = _mgs(columns(draw()))
    right = _mgs(columns(draw()))
    sigmas = [kappa ** (-i / (n - 1)) for i in range(n)]
    right_t = _transpose(right)
    scaled = [[sigmas[i] * right_t[i][j] for j in range(n)] for i in range(n)]
    return _matmul(left, scaled), sigmas


def s4_norm(matrix: list[list[float]]) -> float:
    gram = _matmul(matrix, _transpose(matrix))
    acc = sum(value * value for row in gram for value in row)
    return math.sqrt(math.sqrt(acc))


def polar_iteration(
    matrix: list[list[float]],
    schedule: Sequence[tuple[float, float, float]],
    kind: str,
) -> list[list[float]]:
    """Robust S4 normalization, then the (a, b, c) Newton-Schulz steps.

    The storage quantizer is applied to X after the normalization and after
    every step. The polynomial itself stays in binary64, so the defect isolates
    the representation. This is the certificate assumption (split on every
    step), not the CERT6 kernel preset ``residual_steps = 3``.
    """
    margin = f32(ORTHO_MARGIN)
    eps = f32(ORTHO_EPS)
    norm = s4_norm(matrix)
    denom = norm * margin + eps
    factor = 1.0 / denom if denom > 0.0 else 0.0
    state = quantize_matrix(_scale(matrix, factor), kind)
    for coef_a, coef_b, coef_c in schedule:
        gram = _matmul(state, _transpose(state))
        gram_sq = _matmul(gram, gram)
        update = _add(_scale(gram, coef_b), _scale(gram_sq, coef_c))
        state = quantize_matrix(_add(_scale(state, coef_a), _matmul(update, state)), kind)
    return state


def polar_certificate(n: int = POLAR_N) -> dict[str, object]:
    kinds = (
        "fp64",
        "e4m3",
        "e4m3_2slice",
        "bf16",
        "fp16",
        "fp16_e4m3",
        "u8_256",
        "mr_shared",
        "mr_aligned",
    )
    rng = random.Random(SEED)
    rows = []
    for kappa in KAPPAS:
        matrix, sigmas = synthesize_matrix(n, float(kappa), rng)
        analytic = sum(sigma**4 for sigma in sigmas) ** 0.25
        measured = s4_norm(matrix)
        _require(abs(measured - analytic) / analytic < 1e-8, "S4 does not match the singular values")
        margin = f32(ORTHO_MARGIN)
        smallest = sigmas[-1] / (measured * margin)
        for name, schedule in SCHEDULES.items():
            for kind in kinds:
                factor = polar_iteration(matrix, schedule, kind)
                defect = ortho_defect(factor)
                rows.append(
                    {
                        "schedule": name,
                        "steps": len(schedule),
                        "kappa": kappa,
                        "quantizer": kind,
                        "sigma_min_over_s4_margin": smallest.hex(),
                        "ortho_defect_l2": defect.hex(),
                    }
                )
    return {"n": n, "seed": SEED, "rows": rows}


# --- self checks and certificate --------------------------------------------


def _self_check() -> None:
    eigs, off = _jacobi_eigs([[2.0, 1.0], [1.0, 2.0]])
    _require(off < 1e-12, "2x2 Jacobi residual")
    _require(abs(sorted(eigs)[0] - 1.0) < 1e-12 and abs(sorted(eigs)[1] - 3.0) < 1e-12, "2x2 eigenvalues")
    ident = ortho_defect([[1.0, 0.0], [0.0, 1.0]])
    _require(ident < 1e-15, "identity defect")
    _require(frexp_exponent(0.0) == 0, "frexp zero")
    _require(frexp_exponent(1.0) == 1, "frexp one")
    _require(ulp_distance_f64(1.0, math.nextafter(1.0, 2.0)) == 1, "f64 ulp step")
    # RNS round-trip over the whole balanced digit range is exact.
    for digit in range(-MR_KMAX, MR_KMAX + 1, 97):
        restored = _crt_balanced(rns_encode(digit), MR_MODULI)
        _require(restored == digit, f"CRT failed at {digit}")
    _require(_crt_balanced(rns_encode(MR_KMAX), MR_MODULI) == MR_KMAX, "k_max round-trip")
    _require(_crt_balanced(rns_encode(-MR_KMAX), MR_MODULI) == -MR_KMAX, "-k_max round-trip")
    # Integer addition mod 2^64 is a commutative monoid, overflow included.
    overflow_terms = [max_finite_term()] * 4
    # Use a term that actually wraps when there are enough copies: 2^62 four times.
    big_terms = [(1 << 62) + 3, (1 << 62) + 5, (1 << 61) + 7, 11]
    trees = []
    for index in range(32):
        trees.append(_random_tree_sum(big_terms, add_int64, random.Random(index)))
    _require(len(set(trees)) == 1, "wrapped int64 trees diverged")
    _require(trees[0] == wrap_int64(sum(big_terms)), "wrapped tree missed the exact residue")
    del overflow_terms


def _random_fp32_vector(length: int, rng: random.Random) -> list[float]:
    out = []
    for _ in range(length):
        exp = rng.randint(-12, 18)
        mant = rng.randrange(1 << 23)
        sign = rng.randrange(2)
        biased = exp + 127
        bits = (sign << 31) | (biased << 23) | mant
        out.append(struct.unpack("<f", struct.pack("<I", bits))[0])
    return out


def run_certificate() -> dict[str, object]:
    """Full CPU certificate. Raises RuntimeError if a claimed identity fails."""
    _self_check()
    lengths = n_max_int64()
    _require(lengths["N_max"] == 1 << 23, "N_max is not 2^23")
    witness = fp32_order_witness()
    rng = random.Random(SEED)
    random_vec = _random_fp32_vector(256, rng)
    random_trees = reduction_variance(random_vec, N_TREES, SEED + 17)
    _require(random_trees["int64_ulp_span"] == 0, "random-vector int64 span is not 0")
    _require(random_trees["int64_matches_exact_mod_2_64"] == 1, "int64 tree missed the sum")
    _require(int(random_trees["fp32_ulp_span"]) > 0, "fp32 random reduction did not diverge")
    _require(int(random_trees["bf16_ulp_span"]) > 0, "bf16 random reduction did not diverge")
    sandwich = ceiling_sandwich(random_vec)
    errors = quantizer_error_table()
    quintic_gap = {
        "a_ulp": ulp_distance_f64(CERT8_ROBUST[-1][0], float(QUINTIC[0])),
        "b_ulp": ulp_distance_f64(CERT8_ROBUST[-1][1], float(QUINTIC[1])),
        "c_ulp": ulp_distance_f64(CERT8_ROBUST[-1][2], float(QUINTIC[2])),
        "a_abs": (CERT8_ROBUST[-1][0] - float(QUINTIC[0])).hex(),
    }
    polar = polar_certificate()
    source = Path(__file__).read_bytes()
    payload: dict[str, object] = {
        "engine": "mockingbird_int64_fp8_engine",
        "lpi": "LPI-495 U-2",
        "gpu_launched": False,
        "wall_clock_claimed": False,
        "host_safety": "CPU_EXACT_REFERENCE_ONLY",
        "k06": "No uncontrolled laptop GPU timing is reported. Speedup is not claimed.",
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "N_max": lengths,
        "order_witness": {
            key: (value.hex() if isinstance(value, float) else value)
            for key, value in witness.items()
        },
        "random_chunk_trees": random_trees,
        "sandwich": sandwich,
        "quantizer_errors": errors,
        "cert8_last_vs_quintic": quintic_gap,
        "polar": polar,
        "split_flags": "not simulated; quantizer reapplied every step (certificate assumption, not CERT6 preset k=3)",
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    payload["receipt_sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return payload


def main() -> None:
    receipt = run_certificate()
    out = Path(__file__).with_name("mockingbird_int64_fp8_receipt.json")
    out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    lengths = receipt["N_max"]
    trees = receipt["random_chunk_trees"]
    unit = receipt["quantizer_errors"]["e4m3_2slice"]["unit_interval_abs"]
    print("MOCKINGBIRD_INT64_FP8_PASS")
    print(f"source_sha256 {receipt['source_sha256']}")
    print(f"receipt_sha256 {receipt['receipt_sha256']}")
    print(f"N_max {lengths['N_max']}")
    print(f"N_max_shifted {lengths['N_max_shifted']}")
    print(f"int64_ulp_span {trees['int64_ulp_span']}")
    print(f"fp32_ulp_span {trees['fp32_ulp_span']}")
    print(f"bf16_ulp_span {trees['bf16_ulp_span']}")
    print(f"two_slice_unit_abs {unit}")
    print(f"receipt {out}")


if __name__ == "__main__":
    main()
