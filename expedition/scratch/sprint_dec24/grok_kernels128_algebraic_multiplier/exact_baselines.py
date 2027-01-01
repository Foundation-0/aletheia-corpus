"""Exact baselines for five algebraic matrix products.

Independent Python int oracle, schoolbook component GEMMs, strongest
real formulas, exact FP32/FP64, Ozaki splits, limb multiprecision, and
INT8/RNS with Garner CRT. Algebraic product-count ratios, CRT bit range,
and measured wall time are three separate fields and are never folded
into one score.

Public entry points
-------------------
ALGEBRAS, DIM, algebra_catalog, mac_counts
oracle_mul, oracle_matmul
run_method, METHODS
sample_inputs
rns_matmul, crt_garner, crt_explicit
crt_capacity_report, crt_overshoot_witness
feasibility, accumulator_limits
register_gemm_backend
measure_cpu
sram_bank_conflicts, sram_tile_report
prime_power_pool, pool_for_output_bits
cl06_range_report, metric_envelope
run_self_test

GEMM backend contract
---------------------
register_gemm_backend(precision, fn) replaces the CPU loop.
precision is "int", "fp64", or "fp32".
fn(A, B) receives row-major lists and returns C = A B.
This module never calls a GPU. A registered backend that touches a GPU
must be launched by the caller under its own idle guard.
enforce_int32=True on rns_matmul refuses schedules whose signed int32
accumulator cannot hold the worst-case sum. Leave it false only for a
mathematical Python-int certificate.
"""

from __future__ import annotations

import decimal
import json
import os
import sys
import time


class ExactnessError(Exception):
    """Raised when a baseline is outside its exact range."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ExactnessError(msg)


# ---------------------------------------------------------------------------
# Algebras and separated cost fields
# ---------------------------------------------------------------------------

ALGEBRAS = ("R", "hurwitz", "dirac_cl13", "cl06", "e8_zorn_mod256")

DIM = {
    "R": 1,
    "hurwitz": 4,
    "dirac_cl13": 16,
    "cl06": 64,
    "e8_zorn_mod256": 8,
}

# Live bilinear terms that land in one output coordinate, per summand.
# Clifford: each of the d left basis elements pairs with exactly one right.
# Hurwitz Hamilton formula: 4 terms per coordinate (then an exact /2).
# Zorn: 4 terms per coordinate.
TERM_FACTOR = {
    "R": 1,
    "hurwitz": 4,
    "dirac_cl13": 16,
    "cl06": 64,
    "e8_zorn_mod256": 4,
}

# Schoolbook counts every component pair. Optimized counts real multiplies
# in the strongest formula. These ratios are algebraic, not timings, not bits.
SCHOOLBOOK_PER_NKM = {
    "R": 1,
    "hurwitz": 16,
    "dirac_cl13": 256,
    "cl06": 4096,
    "e8_zorn_mod256": 64,
}

OPT_PER_NKM = {
    "R": 1,
    "hurwitz": 8,
    "dirac_cl13": 64,
    "cl06": 512,
    "e8_zorn_mod256": 32,
}

OPT_NAME = {
    "R": "real_gemm",
    "hurwitz": "howell_lafon8",
    "dirac_cl13": "m2h_howell_lafon8",
    "cl06": "real_m8",
    "e8_zorn_mod256": "zorn_fused8",
}

OPT_LAUNCHES_FACTOR = {
    "R": 1,
    "hurwitz": 8,
    "dirac_cl13": 8,
    "cl06": 1,
    "e8_zorn_mod256": 8,
}

METHODS = (
    "oracle",
    "schoolbook",
    "alg_opt",
    "gauss12",
    "packed_fp64",
    "packed_fp32",
    "ozaki_fp64",
    "ozaki_fp32",
    "two_slice_int8",
    "int64_guarded",
    "mp_limb30",
    "rns_garner",
    "rns_explicit",
    "zorn_terms32",
    "zorn_fused8",
)

SCHEMA_KEYS = ("alg_mac_ratio", "crt_bit_range", "measured_wall_ms")

FP64_MAX = 1 << 53
FP32_MAX = 1 << 24
INT64_MAX = (1 << 63) - 1
INT32_MAX = (1 << 31) - 1
BASE30 = 1 << 30

# Nominal channel counts ceil(bits / 7). They are NOT a capacity proof.
# Capacity is the measured prime product below.
NOMINAL_PRIME_COUNTS = {64: 10, 128: 19, 180: 26, 256: 37}

CONSUMER_FP64_NOTE = (
    "A consumer SM86 laptop throttles FP64 to 1/64 of FP32. "
    "This module does not measure that ratio and does not extrapolate it. "
    "Exact FP32 and Ozaki-FP32 are first-class baselines because of that throttle."
)


def alg_mac_ratio(algebra: str) -> str:
    s = SCHOOLBOOK_PER_NKM[algebra]
    o = OPT_PER_NKM[algebra]
    g = math_gcd(s, o)
    return "%d/%d" % (s // g, o // g)


def math_gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def mac_counts(algebra: str, n: int, k: int, m: int) -> dict:
    """Exact multiply counts for an n-by-k times k-by-m product.

    Operation counts only. Not time, not CRT bits.
    """
    require(algebra in DIM, "unknown algebra")
    vol = n * k * m
    per = OPT_PER_NKM[algebra]
    return {
        "algebra": algebra,
        "n": n,
        "k": k,
        "m": m,
        "schoolbook_multiplies": SCHOOLBOOK_PER_NKM[algebra] * vol,
        "optimized_multiplies": per * vol,
        "gauss12_multiplies": (12 * vol) if algebra == "hurwitz" else None,
        "alg_mac_ratio": alg_mac_ratio(algebra),
        "optimized_name": OPT_NAME[algebra],
        "optimized_gemm_launches": OPT_LAUNCHES_FACTOR[algebra],
        "crt_bit_range": None,
    }


def algebra_catalog() -> list:
    rows = []
    for name in ALGEBRAS:
        rows.append(
            {
                "algebra": name,
                "dimension": DIM[name],
                "negative_control": name == "R",
                "associative": name != "e8_zorn_mod256",
                "schoolbook_macs_per_nkm": SCHOOLBOOK_PER_NKM[name],
                "optimized_macs_per_nkm": OPT_PER_NKM[name],
                "alg_mac_ratio": alg_mac_ratio(name),
                "optimized_name": OPT_NAME[name],
                "optimized_gemm_launches": OPT_LAUNCHES_FACTOR[name],
                "crt_bit_range": None,
                "output_modulus": 256 if name == "e8_zorn_mod256" else None,
            }
        )
    return rows


def accumulator_limits() -> dict:
    """Signed int32 ceilings. The unsigned 16512 figure overflows int32."""
    lane4_u8 = 4 * 255 * 255
    lane4_i7 = 4 * 127 * 127
    lane1_u8 = 255 * 255
    lane1_c125 = 125 * 125
    return {
        "signed_int32_max": INT32_MAX,
        "k_max_signed_int32_lanes4_abs255": INT32_MAX // lane4_u8,
        "k_max_unsigned_u32_lanes4_abs255_NOT_SAFE": ((1 << 32) - 1) // lane4_u8,
        "k_max_signed_int32_lanes4_abs127": INT32_MAX // lane4_i7,
        "k_max_signed_int32_abs127": INT32_MAX // (127 * 127),
        "k_max_signed_int32_lanes1_abs255": INT32_MAX // lane1_u8,
        "k_max_signed_int32_lanes1_centered125": INT32_MAX // lane1_c125,
        "formula": "floor((2^31-1) / (lanes * max_abs^2))",
        "note": (
            "8256 is floor((2^31-1)/(4*255^2)). "
            "16512 is the unsigned 32-bit analogue and is not a safe int32 limit. "
            "33286 is floor((2^31-1)/(4*127^2)) for centered int8 lanes. "
            "33025 is floor((2^31-1)/(255^2)) for one unreduced lane. "
            "enforce_int32 reads centered residues: 255 mod 251 is 4, "
            "while 125 stays 125, and floor((2^31-1)/125^2) is 137438."
        ),
    }


def guard_int32(k: int, lanes: int, max_abs: int) -> None:
    require(k >= 0 and lanes > 0 and max_abs >= 0, "bad int32 guard")
    worst = k * lanes * max_abs * max_abs
    require(worst <= INT32_MAX, "signed int32 accumulator exceeded")


# ---------------------------------------------------------------------------
# Primes, CRT, pools
# ---------------------------------------------------------------------------

def primes_upto(n: int) -> list:
    if n < 2:
        return []
    sieve = [True] * (n + 1)
    sieve[0] = False
    sieve[1] = False
    p = 2
    while p * p <= n:
        if sieve[p]:
            q = p * p
            while q <= n:
                sieve[q] = False
                q += p
        p += 1
    return [i for i, flag in enumerate(sieve) if flag]


ODD_PRIMES_251 = [p for p in primes_upto(251) if p > 2]
PRIMES_15BIT = [p for p in primes_upto(32749) if p > 2]
require(len(ODD_PRIMES_251) == 53, "expected 53 odd primes <= 251")
require(PRIMES_15BIT[-1] == 32749, "expected 32749 in the 15-bit pool")


def prod_int(values: list) -> int:
    acc = 1
    for v in values:
        acc *= v
    return acc


def log2_round2(n: int) -> str:
    require(n > 0, "log2 of nonpositive")
    return log2_digits(n, 2)


def log2_digits(n: int, places: int) -> str:
    require(n > 0 and places >= 0, "log2 digits")
    ctx = decimal.Context(prec=200, rounding=decimal.ROUND_HALF_UP)
    with decimal.localcontext(ctx):
        val = decimal.Decimal(n).ln() / decimal.Decimal(2).ln()
        quantum = decimal.Decimal("1").scaleb(-places)
        return format(val.quantize(quantum), "f")


def floor_log2(n: int) -> int:
    require(n > 0, "log2 of nonpositive")
    return n.bit_length() - 1


_POOL_ODD = prod_int(ODD_PRIMES_251)
_POOL_MIXED = _POOL_ODD * 256
POOL_ODD_FLOOR_LOG2 = floor_log2(_POOL_ODD)
POOL_ODD_LOG2 = log2_round2(_POOL_ODD)
POOL_MIXED_FLOOR_LOG2 = floor_log2(_POOL_MIXED)
POOL_MIXED_LOG2 = log2_round2(_POOL_MIXED)


def maximal_prime_powers(limit: int) -> list:
    """Largest p^k <= limit for every prime p <= limit. One power per prime."""
    powers = []
    for p in primes_upto(limit):
        pk = p
        while pk * p <= limit:
            pk *= p
        powers.append(pk)
    return powers


def _lcm_through(limit: int) -> int:
    acc = 1
    for value in range(1, limit + 1):
        acc = acc // math_gcd(acc, value) * value
    return acc


# Odd single-byte channels: replace 3,5,7,11,13 by their maximal powers <= 251.
# Those powers are also the maximal odd prime powers <= 256, since the next
# power of each jumps past 256. Sorted ascending so largest-first scans work.
_ODD_PRIME_POWER_LIST = tuple(sorted(p for p in maximal_prime_powers(256) if p % 2 == 1))
ODD_PRIME_POWERS = list(_ODD_PRIME_POWER_LIST)
_POOL_PP_ODD = prod_int(ODD_PRIME_POWERS)
_POOL_PP_MIXED = _POOL_PP_ODD * 256
_LCM_256 = _lcm_through(256)
require(prod_int(maximal_prime_powers(256)) == _LCM_256, "prime powers must equal lcm(1..256)")
require(len(ODD_PRIME_POWERS) == 53, "expected 53 odd prime-power channels")
require(ODD_PRIME_POWERS[-1] == 251, "largest odd prime power")
require(3 not in ODD_PRIME_POWERS and 243 in ODD_PRIME_POWERS, "3^5 replaces 3")


def _largest_prefix(pool: list, count: int) -> list:
    return list(reversed(pool[-count:]))


def minimal_largest(pool: list, bits: int, lead: list | None = None) -> tuple:
    """Smallest suffix of `pool` (largest primes) whose product meets `bits`.

    `bits` is a floor(log2(product)) target. Returns (moduli, product).
    """
    mods = [] if lead is None else list(lead)
    modulus = prod_int(mods) if mods else 1
    if floor_log2(modulus) >= bits and mods:
        return mods, modulus
    for p in reversed(pool):
        mods.append(p)
        modulus *= p
        if floor_log2(modulus) >= bits:
            return mods, modulus
    raise ExactnessError("pool cannot reach %d bits" % bits)


def pool_for_output_bits(bits: int, mixed_radix: bool = False, prime_powers: bool = False) -> tuple:
    lead = [256] if mixed_radix else None
    # 256 is coprime to every odd prime and every odd prime power.
    pool = ODD_PRIME_POWERS if prime_powers else ODD_PRIMES_251
    return minimal_largest(pool, bits, lead)


def prime_power_pool() -> dict:
    """Single-byte coprime ceiling: maximal prime powers, equal to lcm(1..256).

    Odd channels stay pairwise coprime, at most 251, and invertible for the
    factor-8 unpack. The lane 256 is coprime to them and is not an unpack
    modulus: 8 has no inverse mod 256. Hurwitz and Dirac field embeddings
    stay on odd primes. Ordinary integers and the Cl(0,6) integer matrices
    may use the prime-power channels.
    """
    replaced = {3: 243, 5: 125, 7: 49, 11: 121, 13: 169}
    odds = ODD_PRIME_POWERS
    require(all(value in odds for value in replaced.values()), "replacement powers")
    require(all(key not in odds for key in replaced), "small primes removed")
    unreplaced = [p for p in ODD_PRIMES_251 if p not in replaced]
    require(len(unreplaced) == 48, "48 unreplaced odd primes")
    require(all(p in odds for p in unreplaced), "unreplaced primes kept")
    lift = 1
    for prime, power in replaced.items():
        require(power % prime == 0, "power not a multiple of its prime")
        lift *= power // prime
    require(lift == 2027025, "bit-lift multiplier")
    require(_POOL_PP_ODD == _POOL_ODD * lift, "prime-power product")
    require(_POOL_PP_MIXED == _LCM_256, "mixed prime powers equal lcm(1..256)")
    for i, left in enumerate(odds):
        require(1 <= left <= 251, "odd channel byte bound")
        require(math_gcd(left, 256) == 1, "odd channel shares a factor with 256")
        require(math_gcd(left, 8) == 1, "unpack factor shares a factor")
        pow(8, -1, left)
        require(left // 2 <= 125, "balanced residue above 125")
        for right in odds[i + 1:]:
            require(math_gcd(left, right) == 1, "prime-power channels not coprime")
    inv8_on_256 = True
    try:
        pow(8, -1, 256)
    except ValueError:
        inv8_on_256 = False
    require(inv8_on_256 is False, "8 must not be invertible mod 256")
    # lcm(1..256) is exactly the product of maximal prime powers. A pairwise
    # coprime family drawn from 1..256 uses each prime at most once, and that
    # power cannot exceed the maximal one, so its product cannot exceed lcm.
    for p in primes_upto(256):
        pk = p
        while pk * p <= 256:
            pk *= p
        require(_LCM_256 % pk == 0, "lcm missing a maximal power")
        require(_LCM_256 % (pk * p) != 0, "lcm exceeds the maximal power")
    odd_log6 = log2_digits(_POOL_PP_ODD, 6)
    mixed_log6 = log2_digits(_POOL_PP_MIXED, 6)
    prime_odd6 = log2_digits(_POOL_ODD, 6)
    prime_mixed6 = log2_digits(_POOL_MIXED, 6)
    lift_log6 = log2_digits(lift, 6)
    counts = {}
    for bits in (64, 128, 180, 256):
        mods, modulus = minimal_largest(odds, bits)
        counts[str(bits)] = {
            "count": len(mods),
            "floor_log2": floor_log2(modulus),
            "largest_channel": mods[0],
            "smallest_channel": mods[-1],
        }
    probe = (1 << 200) - 3
    moduli = [256] + odds
    require(crt_garner([probe % m for m in moduli], moduli) == probe, "prime-power Garner")
    require(crt_garner([(-probe) % m for m in moduli], moduli) == -probe, "prime-power sign")
    return {
        "odd_channel_count": 53,
        "with_lane_256_count": 54,
        "unreplaced_odd_primes": 48,
        "replaced": {str(k): v for k, v in replaced.items()},
        "max_balanced_residue": max(p // 2 for p in odds),
        "factor_8_inverse_on_odd_channels": True,
        "factor_8_inverse_on_lane_256": False,
        "equals_lcm_1_to_256": True,
        "odd_log2_digits6": odd_log6,
        "mixed_256_log2_digits6": mixed_log6,
        "odd_floor_log2": floor_log2(_POOL_PP_ODD),
        "mixed_256_floor_log2": floor_log2(_POOL_PP_MIXED),
        "prime_only_odd_log2_digits6": prime_odd6,
        "prime_only_mixed_log2_digits6": prime_mixed6,
        "lift_numerator": lift,
        "lift_log2_digits6": lift_log6,
        "minimal_largest_counts": counts,
        "hurwitz_and_dirac_stay_on_primes": True,
        "separate_from_alg_mac_ratio": True,
    }


def crt_holds(worst_abs: int, modulus: int) -> bool:
    """True when every integer in [-worst_abs, worst_abs] has a unique residue."""
    return worst_abs >= 0 and modulus > 0 and 2 * worst_abs < modulus


def modinv(a: int, modulus: int) -> int:
    return pow(a % modulus, -1, modulus)


def crt_explicit_unreduced(residues: list, moduli: list) -> int:
    modulus = prod_int(moduli)
    acc = 0
    for residue, p in zip(residues, moduli):
        rest = modulus // p
        acc += (residue % p) * rest * modinv(rest, p)
    return acc


def crt_explicit(residues: list, moduli: list) -> int:
    modulus = prod_int(moduli)
    acc = crt_explicit_unreduced(residues, moduli) % modulus
    if acc > modulus // 2:
        acc -= modulus
    return acc


def crt_garner_unsigned(residues: list, moduli: list) -> int:
    """Mixed-radix Garner / valli. Digits stay < moduli[i]. No final mod M.

    Horner assembly returns the unique representative in [0, M).
    """
    coeffs = []
    for i, p in enumerate(moduli):
        acc = residues[i] % p
        for j in range(i):
            acc = (acc - coeffs[j]) % p
            acc = (acc * modinv(moduli[j], p)) % p
        coeffs.append(acc)
    value = 0
    for i in range(len(moduli) - 1, -1, -1):
        value = value * moduli[i] + coeffs[i]
    return value


def to_signed(value: int, modulus: int) -> int:
    value %= modulus
    if value > modulus // 2:
        value -= modulus
    return value


def crt_garner(residues: list, moduli: list) -> int:
    modulus = prod_int(moduli)
    return to_signed(crt_garner_unsigned(residues, moduli), modulus)


def crt_overshoot_witness() -> dict:
    """Explicit CRT vs Garner on 256 plus the 8 largest 16-bit primes."""
    primes = [p for p in primes_upto(65536) if p >= 32768]
    group = primes[-8:]
    moduli = [256] + group
    modulus = prod_int(moduli)
    residues = [p - 1 for p in moduli]
    unreduced = crt_explicit_unreduced(residues, moduli)
    garner_u = crt_garner_unsigned(residues, moduli)
    explicit_s = to_signed(unreduced, modulus)
    garner_s = to_signed(garner_u, modulus)
    require(0 <= garner_u < modulus, "garner left [0, M)")
    require(explicit_s == garner_s, "garner disagreed with explicit CRT")
    # Digit stage: each Garner digit is reduced mod p_i, so its bit length
    # cannot exceed the largest modulus bit length.
    return {
        "moduli": moduli,
        "modulus_bit_length": modulus.bit_length(),
        "modulus_floor_log2": floor_log2(modulus),
        "explicit_unreduced_bit_length": unreduced.bit_length(),
        "overshoot_bits": unreduced.bit_length() - modulus.bit_length(),
        "garner_digit_max_bit_length": max(p.bit_length() for p in moduli),
        "garner_final_mod_used": False,
        "garner_matches_explicit": True,
    }


def _worst_abs(algebra: str, n: int, b_in: int) -> int:
    # Two's-complement inputs: abs <= 2^(b_in-1).
    max_in = 1 << (b_in - 1)
    return n * TERM_FACTOR[algebra] * max_in * max_in


def crt_capacity_report(n: int = 1024) -> dict:
    nominal = {}
    for bits, count in NOMINAL_PRIME_COUNTS.items():
        large = _largest_prefix(ODD_PRIMES_251, count)
        small = ODD_PRIMES_251[:count]
        nominal[str(bits)] = {
            "nominal_count": count,
            "largest_floor_log2": floor_log2(prod_int(large)),
            "largest_meets_target": floor_log2(prod_int(large)) >= bits,
            "smallest_floor_log2": floor_log2(prod_int(small)),
            "smallest_meets_target": floor_log2(prod_int(small)) >= bits,
        }
    minimal = {}
    for bits in (64, 128, 180, 256):
        mods, modulus = minimal_largest(ODD_PRIMES_251, bits)
        minimal[str(bits)] = {
            "count": len(mods),
            "floor_log2": floor_log2(modulus),
            "smallest_prime": mods[-1],
            "largest_prime": mods[0],
        }
    rows = []
    for algebra in ALGEBRAS:
        for b_in in (64, 128, 180, 256):
            worst = _worst_abs(algebra, n, b_in)
            need_mods, need_mod = None, None
            fits_15 = False
            count_15 = None
            if not crt_holds(worst, _POOL_MIXED):
                try:
                    need_mods, need_mod = minimal_largest(PRIMES_15BIT, worst.bit_length() + 1)
                    # bit_length target is only a proxy; enforce the exact predicate.
                    while not crt_holds(worst, need_mod):
                        # add the next-smaller prime if the proxy was short
                        used = set(need_mods)
                        nxt = None
                        for p in reversed(PRIMES_15BIT):
                            if p not in used:
                                nxt = p
                                break
                        if nxt is None:
                            break
                        need_mods.append(nxt)
                        need_mod *= nxt
                    fits_15 = crt_holds(worst, need_mod)
                    count_15 = len(need_mods) if fits_15 else None
                except ExactnessError:
                    fits_15 = False
            rows.append(
                {
                    "algebra": algebra,
                    "n": n,
                    "b_in": b_in,
                    "regime": "II",
                    "worst_abs_bit_length": worst.bit_length(),
                    "fits_odd_prime_pool_333": crt_holds(worst, _POOL_ODD),
                    "fits_mixed_256_pool_341": crt_holds(worst, _POOL_MIXED),
                    "fits_prime_power_mixed_362": crt_holds(worst, _POOL_PP_MIXED),
                    "int16_prime_count_if_needed": count_15,
                    "int16_fallback_fits": fits_15 or crt_holds(worst, _POOL_MIXED),
                }
            )
    return {
        "odd_prime_count": len(ODD_PRIMES_251),
        "odd_prime_max": 251,
        "pool_odd_floor_log2": POOL_ODD_FLOOR_LOG2,
        "pool_odd_log2": POOL_ODD_LOG2,
        "pool_odd_log2_digits6": log2_digits(_POOL_ODD, 6),
        "pool_mixed_256_floor_log2": POOL_MIXED_FLOOR_LOG2,
        "pool_mixed_256_log2": POOL_MIXED_LOG2,
        "pool_mixed_256_log2_digits6": log2_digits(_POOL_MIXED, 6),
        "lane0_256_extra_bits": 8,
        "nominal_counts_are_not_capacity": nominal,
        "minimal_largest_prime_counts": minimal,
        "regime_II_rows": rows,
        "single_byte_note": (
            "Regime I asks only that the output dynamic range fit in the pool. "
            "Regime II feeds b_in-bit inputs through an N-term product. "
            "At N=1024 the 180-bit and 256-bit input rows overflow both the "
            "333-bit odd pool and the 341-bit mixed pool. Those rows need "
            "primes past 255, so the channel is no longer a single int8 byte."
        ),
    }


# ---------------------------------------------------------------------------
# Matrix helpers and GEMM backends
# ---------------------------------------------------------------------------

_BACKENDS = {"int": None, "fp64": None, "fp32": None}


def register_gemm_backend(precision: str, fn) -> None:
    require(precision in _BACKENDS, "backend precision must be int, fp64, or fp32")
    _BACKENDS[precision] = fn


def as_int(value: object) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ExactnessError("expected Python int")
    return value


def shape_of(mat: list) -> tuple:
    require(len(mat) > 0 and len(mat[0]) > 0, "empty matrix")
    cols = len(mat[0])
    for row in mat:
        require(len(row) == cols, "ragged matrix")
    return len(mat), cols


def zeros(rows: int, cols: int) -> list:
    return [[0] * cols for _ in range(rows)]


def mat_add(a: list, b: list, scale: int = 1) -> list:
    n = len(a)
    m = len(a[0])
    out = zeros(n, m)
    for i in range(n):
        ai = a[i]
        bi = b[i]
        oi = out[i]
        for j in range(m):
            oi[j] = ai[j] + scale * bi[j]
    return out


def mat_scale(a: list, scale: int) -> list:
    return [[scale * v for v in row] for row in a]


def mat_neg(a: list) -> list:
    return mat_scale(a, -1)


def exact_half_mat(a: list) -> list:
    out = zeros(len(a), len(a[0]))
    for i, row in enumerate(a):
        for j, v in enumerate(row):
            require((v & 1) == 0, "exact half on an odd integer")
            out[i][j] = v // 2
    return out


def max_abs_mat(a: list) -> int:
    m = 0
    for row in a:
        for v in row:
            av = -v if v < 0 else v
            if av > m:
                m = av
    return m


def hcat(blocks: list) -> list:
    n = len(blocks[0])
    out = []
    for i in range(n):
        row = []
        for block in blocks:
            row.extend(block[i])
        out.append(row)
    return out


def vcat(blocks: list) -> list:
    out = []
    for block in blocks:
        for row in block:
            out.append(row[:])
    return out


def gemm_int(a: list, b: list) -> list:
    backend = _BACKENDS["int"]
    if backend is not None:
        return backend(a, b)
    n, k = shape_of(a)
    k2, m = shape_of(b)
    require(k == k2, "gemm shape")
    c = zeros(n, m)
    for i in range(n):
        ai = a[i]
        ci = c[i]
        for t in range(k):
            aval = ai[t]
            if aval == 0:
                continue
            bt = b[t]
            for j in range(m):
                ci[j] += aval * bt[j]
    return c


def gemm_mod(a: list, b: list, modulus: int, enforce_int32: bool) -> list:
    require(modulus > 1, "modulus")
    if enforce_int32:
        guard_int32(len(b), 1, max(max_abs_mat(a), max_abs_mat(b), 0))
    raw = gemm_int(a, b)
    return [[v % modulus for v in row] for row in raw]


def _float_to_int(value: float) -> int:
    iv = int(value)
    if float(iv) != value:
        raise ExactnessError("non-integral float in an exact GEMM")
    return iv


def gemm_fp(a: list, b: list, precision: str) -> list:
    backend = _BACKENDS[precision]
    n, k = shape_of(a)
    k2, m = shape_of(b)
    require(k == k2, "gemm shape")
    bound = FP64_MAX if precision == "fp64" else FP32_MAX
    ma = max_abs_mat(a)
    mb = max_abs_mat(b)
    require(ma <= bound and mb <= bound, "input exceeds exact float range")
    require(k * ma * mb <= bound, "accumulator exceeds exact float range")
    if backend is not None:
        raw = backend(a, b)
        return [[_float_to_int(v) for v in row] for row in raw]
    c = zeros(n, m)
    for i in range(n):
        ai = a[i]
        ci = c[i]
        acc = [0.0] * m
        for t in range(k):
            aval = float(ai[t])
            if aval == 0.0:
                continue
            bt = b[t]
            for j in range(m):
                acc[j] += aval * float(bt[j])
        for j in range(m):
            ci[j] = _float_to_int(acc[j])
    return c


def gemm_int64(a: list, b: list) -> list:
    n, k = shape_of(a)
    k2, _m = shape_of(b)
    require(k == k2, "gemm shape")
    ma = max_abs_mat(a)
    mb = max_abs_mat(b)
    # Order-independent certificate: sum of absolute products, not an FP tree.
    require(k * ma * mb <= INT64_MAX, "int64 absolute accumulator exceeded")
    return gemm_int(a, b)


def _limbs(value: int) -> tuple:
    neg = value < 0
    y = -value if neg else value
    if y == 0:
        return (0,), False
    out = []
    while y:
        out.append(y & (BASE30 - 1))
        y >>= 30
    return tuple(out), neg


def _from_limbs(limbs: list, neg: bool) -> int:
    value = 0
    for digit in reversed(limbs):
        value = (value << 30) + digit
    return -value if neg else value


def mul_limb30(a: int, b: int) -> int:
    if a == 0 or b == 0:
        return 0
    la, na = _limbs(a)
    lb, nb = _limbs(b)
    out = [0] * (len(la) + len(lb))
    for i, da in enumerate(la):
        carry = 0
        j = 0
        while j < len(lb) or carry:
            db = lb[j] if j < len(lb) else 0
            cur = out[i + j] + da * db + carry
            out[i + j] = cur & (BASE30 - 1)
            carry = cur >> 30
            j += 1
            if i + j == len(out) and carry:
                out.append(0)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return _from_limbs(out, na ^ nb)


def gemm_limb30(a: list, b: list) -> list:
    n, k = shape_of(a)
    k2, m = shape_of(b)
    require(k == k2, "gemm shape")
    c = zeros(n, m)
    for i in range(n):
        ai = a[i]
        ci = c[i]
        for t in range(k):
            aval = ai[t]
            if aval == 0:
                continue
            bt = b[t]
            for j in range(m):
                ci[j] += mul_limb30(aval, bt[j])
    return c


def ceil_log2(n: int) -> int:
    require(n >= 1, "ceil_log2")
    return (n - 1).bit_length()


def ozaki_beta(mantissa_bits: int, k: int) -> int:
    """Largest beta with 2*k*(2^beta-1)^2 < 2^mantissa.

    Starts from floor((mantissa - ceil(log2(2k)))/2) and steps down.
    """
    require(k >= 1, "ozaki inner dimension")
    beta = (mantissa_bits - ceil_log2(2 * k)) // 2
    limit = 1 << mantissa_bits
    while beta > 0:
        digit = (1 << beta) - 1
        if 2 * k * digit * digit < limit:
            return beta
        beta -= 1
    raise ExactnessError("ozaki infeasible at this inner dimension")


def _nslices(max_abs: int, beta: int) -> int:
    if max_abs <= 0:
        return 1
    s = 1
    while ((1 << (beta * s)) - 1) < max_abs:
        s += 1
        require(s <= 4096, "too many Ozaki slices")
    return s


def split_matrix(mat: list, beta: int, nslices: int) -> list:
    """Signed base-2^beta digits, each in [-(2^beta-1), 2^beta-1]."""
    base = 1 << beta
    n, m = shape_of(mat)
    slices = [zeros(n, m) for _ in range(nslices)]
    for i in range(n):
        for j in range(m):
            value = mat[i][j]
            neg = value < 0
            y = -value if neg else value
            for s in range(nslices):
                digit = y % base
                y //= base
                slices[s][i][j] = -digit if neg else digit
            require(y == 0, "split truncated")
    return slices


def ozaki_gemm(a: list, b: list, precision: str) -> list:
    mantissa = 53 if precision == "fp64" else 24
    k = len(b)
    beta = ozaki_beta(mantissa, k)
    sa = _nslices(max_abs_mat(a), beta)
    sb = _nslices(max_abs_mat(b), beta)
    slices_a = split_matrix(a, beta, sa)
    slices_b = split_matrix(b, beta, sb)
    n, m = len(a), len(b[0])
    acc = zeros(n, m)
    base = 1 << beta
    for s in range(sa):
        for t in range(sb):
            part = gemm_fp(slices_a[s], slices_b[t], precision)
            shift = base ** (s + t)
            for i in range(n):
                for j in range(m):
                    acc[i][j] += part[i][j] * shift
    return acc


def two_slice_gemm(a: list, b: list) -> list:
    """Exact 2-slice int8 sibling of a residual split. Not an FP8 rounding model.

    Each entry must fit in two signed 8-bit digits: x = d0 + d1*256,
    digits in [-127, 127] after the sign is attached, covering
    [-(256^2-1), 256^2-1] only when the high digit stays inside 8 bits.
    Values outside that range raise ExactnessError.
    """
    beta = 8
    if _nslices(max_abs_mat(a), beta) > 2 or _nslices(max_abs_mat(b), beta) > 2:
        raise ExactnessError("value does not fit in two int8 slices")
    slices_a = split_matrix(a, beta, 2)
    slices_b = split_matrix(b, beta, 2)
    for block in slices_a + slices_b:
        require(max_abs_mat(block) <= 255, "int8 digit out of range")
    n, m = len(a), len(b[0])
    acc = zeros(n, m)
    for s in range(2):
        for t in range(2):
            part = gemm_int(slices_a[s], slices_b[t])
            shift = 1 << (8 * (s + t))
            for i in range(n):
                for j in range(m):
                    acc[i][j] += part[i][j] * shift
    return acc


def gemm_mode(a: list, b: list, mode: str) -> list:
    if mode == "int":
        return gemm_int(a, b)
    if mode == "fp64":
        return gemm_fp(a, b, "fp64")
    if mode == "fp32":
        return gemm_fp(a, b, "fp32")
    if mode == "ozaki64":
        return ozaki_gemm(a, b, "fp64")
    if mode == "ozaki32":
        return ozaki_gemm(a, b, "fp32")
    if mode == "int64":
        return gemm_int64(a, b)
    if mode == "limb30":
        return gemm_limb30(a, b)
    if mode == "slice8":
        return two_slice_gemm(a, b)
    raise ExactnessError("unknown gemm mode")


# ---------------------------------------------------------------------------
# Entries, components, sampling
# ---------------------------------------------------------------------------

def component_mats(mat: list, dim: int) -> list:
    n, m = shape_of(mat)
    out = [zeros(n, m) for _ in range(dim)]
    for i in range(n):
        for j in range(m):
            entry = mat[i][j]
            require(len(entry) == dim, "bad entry width")
            for c in range(dim):
                out[c][i][j] = as_int(entry[c])
    return out


def stack_components(comps: list, modulus: int | None = None) -> list:
    dim = len(comps)
    n, m = shape_of(comps[0])
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            if modulus is None:
                row.append(tuple(comps[c][i][j] for c in range(dim)))
            else:
                row.append(tuple(comps[c][i][j] % modulus for c in range(dim)))
        out.append(row)
    return out


def check_entry(algebra: str, entry: tuple) -> None:
    require(len(entry) == DIM[algebra], "bad dimension")
    for v in entry:
        as_int(v)
    if algebra == "hurwitz":
        bits = [v & 1 for v in entry]
        require(all(b == 0 for b in bits) or all(b == 1 for b in bits), "not a doubled Hurwitz element")


def normalize_inputs(algebra: str, mat: list) -> list:
    n, m = shape_of(mat)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            entry = tuple(as_int(v) for v in mat[i][j])
            if algebra == "e8_zorn_mod256":
                entry = tuple(v & 255 for v in entry)
            check_entry(algebra, entry)
            row.append(entry)
        out.append(row)
    return out


class LCG:
    def __init__(self, seed: int) -> None:
        self.s = seed & 0x7FFFFFFF

    def next(self) -> int:
        self.s = (1103515245 * self.s + 12345) & 0x7FFFFFFF
        return self.s

    def randint(self, lo: int, hi: int) -> int:
        span = hi - lo + 1
        require(span > 0, "bad randint")
        return lo + (self.next() % span)


def _entry_signed(algebra: str, rng: LCG, bound: int) -> tuple:
    d = DIM[algebra]
    if algebra == "hurwitz":
        parity = rng.randint(0, 1)
        vals = []
        for _ in range(d):
            v = rng.randint(0, bound)
            if (v & 1) != parity:
                v = v - 1 if v > 0 else v + 1
            if rng.randint(0, 1) == 1:
                v = -v
            # Keep the chosen parity after negation (negation preserves it).
            vals.append(v)
        # Force the parity in case bound fiddling drifted.
        if any((v & 1) != parity for v in vals):
            vals = [parity if (v & 1) != parity else v for v in vals]
        return tuple(vals)
    if algebra == "e8_zorn_mod256":
        return tuple(rng.randint(0, 255) for _ in range(d))
    return tuple(rng.randint(-bound, bound) for _ in range(d))


def _fill(algebra: str, n: int, m: int, entry_fn) -> list:
    return [[entry_fn() for _ in range(m)] for _ in range(n)]


def sample_inputs(algebra: str, n: int, k: int, m: int, kind: str, bound: int = 5, seed: int = 1) -> tuple:
    """Return (left, right) for a verification case.

    kind is signed, cancellation, or wide_cancellation.
    """
    require(algebra in DIM, "unknown algebra")
    rng = LCG(seed)

    def one() -> tuple:
        return _entry_signed(algebra, rng, bound)

    if kind == "signed":
        return _fill(algebra, n, k, one), _fill(algebra, k, m, one)
    if kind in ("cancellation", "wide_cancellation"):
        # Bilinear cancellation: A*[v, v] times stacked [w, -w] is zero,
        # here left is n by 2 with equal columns and right is [v, -v].
        require(k == 2, "cancellation cases use inner dimension 2")
        cols = [_entry_signed(algebra, rng, bound) for _ in range(n)]
        vecs = [_entry_signed(algebra, rng, bound) for _ in range(m)]
        left = []
        for i in range(n):
            left.append([cols[i], cols[i]])
        right = []
        right.append(list(vecs))
        right.append([tuple(-v for v in vec) for vec in vecs])
        if algebra == "e8_zorn_mod256":
            right[1] = [tuple((-v) & 255 for v in vec) for vec in vecs]
        return left, right
    raise ExactnessError("unknown sample kind")


# ---------------------------------------------------------------------------
# Oracle multiplications (definitional, not the packed baselines)
# ---------------------------------------------------------------------------

def lipschitz_mul(a: tuple, b: tuple) -> tuple:
    w, x, y, z = a
    e, f, g, h = b
    return (
        w * e - x * f - y * g - z * h,
        w * f + x * e + y * h - z * g,
        w * g - x * h + y * e + z * f,
        w * h + x * g - y * f + z * e,
    )


def hurwitz_mul(a: tuple, b: tuple) -> tuple:
    """Doubled Hurwitz product: D(h1 h2) = lip(D1, D2) / 2."""
    check_entry("hurwitz", a)
    check_entry("hurwitz", b)
    raw = lipschitz_mul(a, b)
    out = []
    for v in raw:
        require((v & 1) == 0, "Hurwitz product not divisible by 2")
        out.append(v // 2)
    return tuple(out)


def howell_lafon_mul(a: tuple, b: tuple) -> tuple:
    """8-multiply Howell-Lafon product. Returns the Lipschitz value.

    The four even sums (t4±t5, t6±t7) are divided by 2. That division is
    exact for every integer quaternion, not only Hurwitz elements.
    """
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    t0 = (a0 + a1) * (b0 + b1)
    t1 = (a3 - a2) * (b2 - b3)
    t2 = (a0 - a1) * (b2 + b3)
    t3 = (a2 + a3) * (b0 - b1)
    t4 = (a1 + a3) * (b1 + b2)
    t5 = (a1 - a3) * (b1 - b2)
    t6 = (a0 + a2) * (b0 - b3)
    t7 = (a0 - a2) * (b0 + b3)
    require(((t4 + t5) | (t4 - t5) | (t6 + t7) | (t6 - t7)) & 1 == 0, "HL sum odd")
    u4 = (t4 + t5) // 2
    u5 = (t4 - t5) // 2
    u6 = (t6 + t7) // 2
    u7 = (t6 - t7) // 2
    return (
        t1 - u4 + u6,
        t0 - u4 - u6,
        t2 + u5 + u7,
        t3 + u5 - u7,
    )


def _karatsuba_complex(ar: int, ai: int, br: int, bi: int) -> tuple:
    ac = ar * br
    bd = ai * bi
    return ac - bd, (ar + ai) * (br + bi) - ac - bd


def gauss12_mul(a: tuple, b: tuple) -> tuple:
    """12-multiply complex Karatsuba form of the Lipschitz product. No /2."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    p_re, p_im = _karatsuba_complex(a0, a1, b0, b1)
    q_re, q_im = _karatsuba_complex(a2, a3, b2, -b3)
    r_re, r_im = _karatsuba_complex(a0, a1, b2, b3)
    s_re, s_im = _karatsuba_complex(a2, a3, b0, -b1)
    return (p_re - q_re, p_im - q_im, r_re + s_re, r_im + s_im)


def _reduce_gens(squares: tuple, gens: list) -> tuple:
    sign = 1
    changed = True
    while changed:
        changed = False
        j = 0
        while j < len(gens) - 1:
            if gens[j] == gens[j + 1]:
                sign *= squares[gens[j]]
                del gens[j : j + 2]
                changed = True
            elif gens[j] > gens[j + 1]:
                gens[j], gens[j + 1] = gens[j + 1], gens[j]
                sign = -sign
                changed = True
                j += 1
            else:
                j += 1
    mask = 0
    for g in gens:
        mask |= 1 << g
    return sign, mask


def build_law(squares: tuple) -> list:
    n = len(squares)
    rank = 1 << n
    table = []
    for left in range(rank):
        row = []
        left_gens = [i for i in range(n) if (left >> i) & 1]
        for right in range(rank):
            gens = left_gens + [i for i in range(n) if (right >> i) & 1]
            row.append(_reduce_gens(squares, gens))
        table.append(row)
    return table


LAW_CL13 = build_law((1, -1, -1, -1))
LAW_CL06 = build_law((-1, -1, -1, -1, -1, -1))


def law_mul(table: list, a: tuple, b: tuple) -> tuple:
    rank = len(table)
    out = [0] * rank
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        row = table[i]
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            sign, dest = row[j]
            out[dest] += sign * ai * bj
    return tuple(out)


def _cross(u: tuple, v: tuple) -> tuple:
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def _dot3(u: tuple, v: tuple) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def zorn_mul_int(a: tuple, b: tuple) -> tuple:
    """Split-octonion product on (a, u0, u1, u2, v0, v1, v2, b). Unreduced."""
    aa = a[0]
    ua = (a[1], a[2], a[3])
    va = (a[4], a[5], a[6])
    ba = a[7]
    cc = b[0]
    wb = (b[1], b[2], b[3])
    zb = (b[4], b[5], b[6])
    db = b[7]
    vx = _cross(va, zb)
    ux = _cross(ua, wb)
    out_a = aa * cc + _dot3(ua, zb)
    out_b = ba * db + _dot3(va, wb)
    out_u = (aa * wb[0] + db * ua[0] - vx[0], aa * wb[1] + db * ua[1] - vx[1], aa * wb[2] + db * ua[2] - vx[2])
    out_v = (cc * va[0] + ba * zb[0] + ux[0], cc * va[1] + ba * zb[1] + ux[1], cc * va[2] + ba * zb[2] + ux[2])
    return (out_a, out_u[0], out_u[1], out_u[2], out_v[0], out_v[1], out_v[2], out_b)


# 32 nonzero bilinear terms of the same product. Independent literal table.
ZORN_TERMS = (
    (0, 1, 0, 0), (0, 1, 1, 4), (0, 1, 2, 5), (0, 1, 3, 6),
    (7, 1, 7, 7), (7, 1, 4, 1), (7, 1, 5, 2), (7, 1, 6, 3),
    (1, 1, 0, 1), (1, 1, 1, 7), (1, -1, 5, 6), (1, 1, 6, 5),
    (2, 1, 0, 2), (2, 1, 2, 7), (2, -1, 6, 4), (2, 1, 4, 6),
    (3, 1, 0, 3), (3, 1, 3, 7), (3, -1, 4, 5), (3, 1, 5, 4),
    (4, 1, 4, 0), (4, 1, 7, 4), (4, 1, 2, 3), (4, -1, 3, 2),
    (5, 1, 5, 0), (5, 1, 7, 5), (5, 1, 3, 1), (5, -1, 1, 3),
    (6, 1, 6, 0), (6, 1, 7, 6), (6, 1, 1, 2), (6, -1, 2, 1),
)


def zorn_mul_terms(a: tuple, b: tuple) -> tuple:
    out = [0] * 8
    for dest, sign, i, j in ZORN_TERMS:
        out[dest] += sign * a[i] * b[j]
    return tuple(out)


def oracle_mul(algebra: str, a: tuple, b: tuple) -> tuple:
    if algebra == "R":
        return (as_int(a[0]) * as_int(b[0]),)
    if algebra == "hurwitz":
        return hurwitz_mul(a, b)
    if algebra == "dirac_cl13":
        return law_mul(LAW_CL13, a, b)
    if algebra == "cl06":
        return law_mul(LAW_CL06, a, b)
    if algebra == "e8_zorn_mod256":
        raw = zorn_mul_int(tuple(v & 255 for v in a), tuple(v & 255 for v in b))
        return tuple(v & 255 for v in raw)
    raise ExactnessError("unknown algebra")


def oracle_matmul(algebra: str, left: list, right: list) -> list:
    left_n = normalize_inputs(algebra, left)
    right_n = normalize_inputs(algebra, right)
    n, k = shape_of(left_n)
    k2, m = shape_of(right_n)
    require(k == k2, "oracle shape")
    dim = DIM[algebra]
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            acc = [0] * dim
            for t in range(k):
                prod = oracle_mul(algebra, left_n[i][t], right_n[t][j])
                for c in range(dim):
                    acc[c] += prod[c]
            if algebra == "e8_zorn_mod256":
                row.append(tuple(v & 255 for v in acc))
            else:
                row.append(tuple(acc))
        out.append(row)
    return out


# ---------------------------------------------------------------------------
# Real matrix models: M2(H) for Dirac, M8(Z) for Cl(0,6)
# ---------------------------------------------------------------------------

def qadd(a: tuple, b: tuple) -> tuple:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def qscale(a: tuple, s: int) -> tuple:
    return (s * a[0], s * a[1], s * a[2], s * a[3])


def qzero() -> tuple:
    return (0, 0, 0, 0)


def m2h_mul(a: list, b: list) -> list:
    out = [[qzero(), qzero()], [qzero(), qzero()]]
    for i in range(2):
        for j in range(2):
            out[i][j] = qadd(lipschitz_mul(a[i][0], b[0][j]), lipschitz_mul(a[i][1], b[1][j]))
    return out


def m2h_add(a: list, b: list, scale: int = 1) -> list:
    return [[qadd(a[i][j], qscale(b[i][j], scale)) for j in range(2)] for i in range(2)]


def _m2h_basis() -> tuple:
    one = (1, 0, 0, 0)
    z = (0, 0, 0, 0)
    ii = (0, 1, 0, 0)
    jj = (0, 0, 1, 0)
    kk = (0, 0, 0, 1)

    def neg(q: tuple) -> tuple:
        return qscale(q, -1)

    gens = [
        [[z, one], [one, z]],
        [[ii, z], [z, neg(ii)]],
        [[jj, z], [z, neg(jj)]],
        [[kk, z], [z, neg(kk)]],
    ]
    basis = [None] * 16
    basis[0] = [[one, z], [z, one]]
    for mask in range(1, 16):
        bit = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << bit)
        basis[mask] = m2h_mul(gens[bit], basis[rest])
    return tuple(basis)


def _flatten_m2h(mat: list) -> list:
    flat = []
    for i in range(2):
        for j in range(2):
            flat.extend(mat[i][j])
    return flat


def _scaled_inverse(columns: list) -> tuple:
    """Invert an integer matrix given by columns. Returns (num, den) with inv = num/den."""
    n = len(columns)
    mat = [[Fraction(columns[c][r]) for c in range(n)] for r in range(n)]
    for i in range(n):
        mat[i].extend(Fraction(1 if i == j else 0) for j in range(n))
    rank = 0
    for col in range(n):
        piv = None
        for i in range(rank, n):
            if mat[i][col] != 0:
                piv = i
                break
        require(piv is not None, "singular change of basis")
        mat[rank], mat[piv] = mat[piv], mat[rank]
        pivot = mat[rank][col]
        for j in range(col, 2 * n):
            mat[rank][j] /= pivot
        for i in range(n):
            if i == rank or mat[i][col] == 0:
                continue
            factor = mat[i][col]
            for j in range(col, 2 * n):
                mat[i][j] -= factor * mat[rank][j]
        rank += 1
    den = 1
    for i in range(n):
        for j in range(n):
            den = _lcm(den, mat[i][n + j].denominator)
    num = [[int(mat[i][n + j] * den) for j in range(n)] for i in range(n)]
    return num, den


def _lcm(a: int, b: int) -> int:
    return a // math_gcd(a, b) * b


class Fraction:  # local name resolved after import below
    pass


from fractions import Fraction as _Fraction  # noqa: E402

Fraction = _Fraction


M2H_BASIS = _m2h_basis()
_M2H_COLS = [_flatten_m2h(M2H_BASIS[i]) for i in range(16)]
M2H_INV_NUM, M2H_INV_DEN = _scaled_inverse(_M2H_COLS)


def embed_m2h(coef: tuple) -> list:
    acc = [[qzero(), qzero()], [qzero(), qzero()]]
    for c, mat in zip(coef, M2H_BASIS):
        if c == 0:
            continue
        acc = m2h_add(acc, mat, c)
    return acc


def decode_m2h(mat: list) -> tuple:
    flat = _flatten_m2h(mat)
    coef = []
    for i in range(16):
        acc = 0
        row = M2H_INV_NUM[i]
        for j, v in enumerate(flat):
            rij = row[j]
            if rij:
                acc += rij * v
        require(acc % M2H_INV_DEN == 0, "dirac decode not dyadic")
        coef.append(acc // M2H_INV_DEN)
    return tuple(coef)


def _eye(n: int) -> list:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def _matmul_small(a: list, b: list) -> list:
    n = len(a)
    m = len(b[0])
    k = len(b)
    out = zeros(n, m)
    for i in range(n):
        for t in range(k):
            aval = a[i][t]
            if aval == 0:
                continue
            bt = b[t]
            row = out[i]
            for j in range(m):
                row[j] += aval * bt[j]
    return out


def _kron(a: list, b: list) -> list:
    n = len(a)
    m = len(a[0])
    p = len(b)
    q = len(b[0])
    out = zeros(n * p, m * q)
    for i in range(n):
        for j in range(m):
            aij = a[i][j]
            if aij == 0:
                continue
            for r in range(p):
                for c in range(q):
                    out[i * p + r][j * q + c] = aij * b[r][c]
    return out


_I2 = [[1, 0], [0, 1]]
_X2 = [[0, 1], [1, 0]]
_Z2 = [[1, 0], [0, -1]]
_J2 = [[0, -1], [1, 0]]
_PAULI = {"I": _I2, "X": _X2, "Z": _Z2, "J": _J2}
_CL06_LABELS = ("IIJ", "IJX", "XJZ", "ZJZ", "JIZ", "JXX")


def _cl06_generators() -> list:
    gens = []
    for label in _CL06_LABELS:
        acc = _PAULI[label[0]]
        for ch in label[1:]:
            acc = _kron(acc, _PAULI[ch])
        gens.append(acc)
    return gens


def _cl06_basis() -> list:
    gens = _cl06_generators()
    basis = [None] * 64
    basis[0] = _eye(8)
    for mask in range(1, 64):
        bit = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << bit)
        basis[mask] = _matmul_small(gens[bit], basis[rest])
    return basis


CL06_BASIS = _cl06_basis()
_CL06_COLS = [[CL06_BASIS[col][r][c] for r in range(8) for c in range(8)] for col in range(64)]
CL06_INV_NUM, CL06_INV_DEN = _scaled_inverse(_CL06_COLS)


def embed_cl06(coef: tuple) -> list:
    acc = zeros(8, 8)
    for c, mat in zip(coef, CL06_BASIS):
        if c == 0:
            continue
        for i in range(8):
            row = acc[i]
            src = mat[i]
            for j in range(8):
                sij = src[j]
                if sij:
                    row[j] += c * sij
    return acc


def pack_l1(basis: list) -> int:
    """Max over entries of the sum of absolute basis coefficients at that entry."""
    dim = len(basis[0])
    best = 0
    for i in range(dim):
        for j in range(dim):
            acc = 0
            for mat in basis:
                value = mat[i][j]
                acc += -value if value < 0 else value
            if acc > best:
                best = acc
    return best


CL06_PACK_L1 = pack_l1(CL06_BASIS)


def cl06_packed_accumulator(n: int, b_max: int) -> int:
    """Worst packed GEMM magnitude: inner width 8N, each entry at most L1 * b_max."""
    require(n >= 0 and b_max >= 0, "cl06 packed bound")
    k_eff = 8 * n
    amax = CL06_PACK_L1 * b_max
    return k_eff * amax * amax


def cl06_range_report() -> dict:
    require(CL06_PACK_L1 == 8, "Cl(0,6) pack L1")
    tight = False
    for i in range(8):
        for j in range(8):
            acc = 0
            for mat in CL06_BASIS:
                value = mat[i][j]
                acc += -value if value < 0 else value
            if acc == CL06_PACK_L1:
                tight = True
    require(tight, "pack L1 is not achieved")
    # Sign-aligned coefficients of absolute value b_max hit the L1 bound.
    hit_i = hit_j = None
    for i in range(8):
        for j in range(8):
            acc = 0
            for mat in CL06_BASIS:
                value = mat[i][j]
                acc += -value if value < 0 else value
            if acc == CL06_PACK_L1:
                hit_i, hit_j = i, j
                break
        if hit_i is not None:
            break
    coef = []
    for mat in CL06_BASIS:
        value = mat[hit_i][hit_j]
        if value > 0:
            coef.append(16)
        elif value < 0:
            coef.append(-16)
        else:
            coef.append(0)
    packed = embed_cl06(tuple(coef))
    require(packed[hit_i][hit_j] == CL06_PACK_L1 * 16, "L1 not tight on a real element")
    # Modular reduction folds that blown-up entry back into a balanced residue.
    folded = center_mod(packed[hit_i][hit_j], 251)
    require(abs(folded) <= 125, "mod p did not absorb the pack")
    n64 = cl06_packed_accumulator(64, 16)
    n256 = cl06_packed_accumulator(256, 8)
    n512 = cl06_packed_accumulator(512, 8)
    n512_over = cl06_packed_accumulator(512, 9)
    require(n64 == 8388608 and n64 < FP32_MAX, "N=64 packed product")
    require(n256 == 8388608 and n256 < FP32_MAX, "N=256 packed product")
    require(n512 == FP32_MAX, "N=512 packed product equals 2^24")
    require(n512_over > FP32_MAX, "N=512 b_max 9 exceeds FP32")
    return {
        "cl06_pack_l1": CL06_PACK_L1,
        "extra_bits_per_operand": 3,
        "extra_bits_per_product": 6,
        "k_eff_factor": 8,
        "n64_bmax16_product": n64,
        "n256_bmax8_product": n256,
        "n512_bmax8_product": n512,
        "fp32_inclusive_accepts_equality": True,
        "mod_p_balanced_max": 125,
        "separate_from_alg_mac_ratio": True,
        "note": (
            "Packing into M8(Z) multiplies entry magnitudes by 8. "
            "One packed FP32 GEMM of inner width 8N stays inside the inclusive "
            "2^24 bound at N=64 with coefficient max 16 and at N=256 with max 8. "
            "At N=512 and coefficient max 8 the bound equals 2^24, which this "
            "module still accepts. Coefficient max 9 at that shape is refused. "
            "Reducing the packed matrix mod an odd prime folds every entry into "
            "a balanced residue at most 125, so the L1 growth does not add channels."
        ),
    }


def decode_cl06(block: list) -> tuple:
    flat = [block[r][c] for r in range(8) for c in range(8)]
    coef = []
    for i in range(64):
        acc = 0
        row = CL06_INV_NUM[i]
        for j, v in enumerate(flat):
            rij = row[j]
            if rij:
                acc += rij * v
        require(acc % CL06_INV_DEN == 0, "cl06 decode not dyadic")
        coef.append(acc // CL06_INV_DEN)
    return tuple(coef)


# ---------------------------------------------------------------------------
# Optimized real formulas on matrices
# ---------------------------------------------------------------------------

def _howell_components(comps_a: list, comps_b: list, mode: str) -> list:
    a0, a1, a2, a3 = comps_a
    b0, b1, b2, b3 = comps_b

    def g(x: list, y: list) -> list:
        return gemm_mode(x, y, mode)

    t0 = g(mat_add(a0, a1), mat_add(b0, b1))
    t1 = g(mat_add(a3, a2, -1), mat_add(b2, b3, -1))
    t2 = g(mat_add(a0, a1, -1), mat_add(b2, b3))
    t3 = g(mat_add(a2, a3), mat_add(b0, b1, -1))
    t4 = g(mat_add(a1, a3), mat_add(b1, b2))
    t5 = g(mat_add(a1, a3, -1), mat_add(b1, b2, -1))
    t6 = g(mat_add(a0, a2), mat_add(b0, b3, -1))
    t7 = g(mat_add(a0, a2, -1), mat_add(b0, b3))
    u4 = exact_half_mat(mat_add(t4, t5))
    u5 = exact_half_mat(mat_add(t4, t5, -1))
    u6 = exact_half_mat(mat_add(t6, t7))
    u7 = exact_half_mat(mat_add(t6, t7, -1))
    c0 = mat_add(mat_add(t1, u6), u4, -1)
    c1 = mat_add(mat_add(t0, u4, -1), u6, -1)
    c2 = mat_add(mat_add(t2, u5), u7)
    c3 = mat_add(mat_add(t3, u5), u7, -1)
    return [c0, c1, c2, c3]


def _hurwitz_from_lipschitz_components(comps: list) -> list:
    return [exact_half_mat(c) for c in comps]


def _gauss12_components(comps_a: list, comps_b: list, mode: str) -> list:
    a0, a1, a2, a3 = comps_a
    b0, b1, b2, b3 = comps_b

    def g(x: list, y: list) -> list:
        return gemm_mode(x, y, mode)

    ac = g(a0, b0)
    bd = g(a1, b1)
    p_re = mat_add(ac, bd, -1)
    p_im = mat_add(mat_add(g(mat_add(a0, a1), mat_add(b0, b1)), ac, -1), bd, -1)
    # (a2 + a3 i)(b2 - b3 i)
    ac2 = g(a2, b2)
    bd2 = g(a3, mat_neg(b3))
    q_re = mat_add(ac2, bd2, -1)
    q_im = mat_add(mat_add(g(mat_add(a2, a3), mat_add(b2, b3, -1)), ac2, -1), bd2, -1)
    ac3 = g(a0, b2)
    bd3 = g(a1, b3)
    r_re = mat_add(ac3, bd3, -1)
    r_im = mat_add(mat_add(g(mat_add(a0, a1), mat_add(b2, b3)), ac3, -1), bd3, -1)
    ac4 = g(a2, b0)
    bd4 = g(a3, mat_neg(b1))
    s_re = mat_add(ac4, bd4, -1)
    s_im = mat_add(mat_add(g(mat_add(a2, a3), mat_add(b0, b1, -1)), ac4, -1), bd4, -1)
    return [
        mat_add(p_re, q_re, -1),
        mat_add(p_im, q_im, -1),
        mat_add(r_re, s_re),
        mat_add(r_im, s_im),
    ]


def opt_hurwitz(left: list, right: list, mode: str, formula: str) -> list:
    la = component_mats(left, 4)
    rb = component_mats(right, 4)
    if formula == "howell":
        lip = _howell_components(la, rb, mode)
    elif formula == "gauss12":
        lip = _gauss12_components(la, rb, mode)
    else:
        raise ExactnessError("unknown hurwitz formula")
    return stack_components(_hurwitz_from_lipschitz_components(lip))


def _pack_dirac(mat: list) -> list:
    n, k = shape_of(mat)
    comps = [zeros(2 * n, 2 * k) for _ in range(4)]
    for i in range(n):
        for j in range(k):
            block = embed_m2h(mat[i][j])
            for bi in range(2):
                for bj in range(2):
                    q = block[bi][bj]
                    for c in range(4):
                        comps[c][2 * i + bi][2 * j + bj] = q[c]
    return comps


def _unpack_dirac(comps: list, n: int, m: int) -> list:
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            block = [[None, None], [None, None]]
            for bi in range(2):
                for bj in range(2):
                    block[bi][bj] = tuple(comps[c][2 * i + bi][2 * j + bj] for c in range(4))
            row.append(decode_m2h(block))
        out.append(row)
    return out


def opt_dirac(left: list, right: list, mode: str) -> list:
    n = len(left)
    m = len(right[0])
    packed_l = _pack_dirac(left)
    packed_r = _pack_dirac(right)
    prod = _howell_components(packed_l, packed_r, mode)
    return _unpack_dirac(prod, n, m)


def _pack_cl06(mat: list) -> list:
    n, k = shape_of(mat)
    big = zeros(8 * n, 8 * k)
    for i in range(n):
        for j in range(k):
            block = embed_cl06(mat[i][j])
            for r in range(8):
                for c in range(8):
                    big[8 * i + r][8 * j + c] = block[r][c]
    return big


def _unpack_cl06(big: list, n: int, m: int) -> list:
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            block = [big[8 * i + r][8 * j : 8 * j + 8] for r in range(8)]
            row.append(decode_cl06(block))
        out.append(row)
    return out


def opt_cl06(left: list, right: list, mode: str) -> list:
    n = len(left)
    m = len(right[0])
    prod = gemm_mode(_pack_cl06(left), _pack_cl06(right), mode)
    return _unpack_cl06(prod, n, m)


FLAT_TO_ENGINE = (0, 2, 3, 4, 5, 6, 7, 1)
ENGINE_TO_FLAT = (0, 7, 1, 2, 3, 4, 5, 6)


def _engine_comps(mat: list) -> list:
    flat = component_mats(mat, 8)
    return [flat[FLAT_TO_ENGINE.index(i)] for i in range(8)]


def _zorn_fused_comps(left_e: list, right_e: list, mode: str) -> list:
    a1, b1, u11, u12, u13, v11, v12, v13 = left_e
    a2, b2, u21, u22, u23, v21, v22, v23 = right_e

    def fuse(ls: list, rs: list) -> list:
        return gemm_mode(hcat(ls), vcat(rs), mode)

    return [
        fuse([a1, u11, u12, u13], [a2, v21, v22, v23]),
        fuse([v11, v12, v13, b1], [u21, u22, u23, b2]),
        fuse([a1, u11, v12, v13], [u21, b2, mat_neg(v23), v22]),
        fuse([a1, u12, v13, v11], [u22, b2, mat_neg(v21), v23]),
        fuse([a1, u13, v11, v12], [u23, b2, mat_neg(v22), v21]),
        fuse([v11, b1, u12, u13], [a2, v21, u23, mat_neg(u22)]),
        fuse([v12, b1, u13, u11], [a2, v22, u21, mat_neg(u23)]),
        fuse([v13, b1, u11, u12], [a2, v23, u22, mat_neg(u21)]),
    ]


def _zorn_terms_comps(left_c: list, right_c: list, mode: str) -> list:
    out = [zeros(len(left_c[0]), len(right_c[0][0])) for _ in range(8)]
    for dest, sign, i, j in ZORN_TERMS:
        prod = gemm_mode(left_c[i], right_c[j], mode)
        out[dest] = mat_add(out[dest], prod, sign)
    return out


def opt_zorn(left: list, right: list, mode: str, schedule: str) -> list:
    if schedule == "fused8":
        prod_e = _zorn_fused_comps(_engine_comps(left), _engine_comps(right), mode)
        flat = [None] * 8
        for engine_i, comp in enumerate(prod_e):
            flat[ENGINE_TO_FLAT[engine_i]] = comp
    elif schedule == "terms32":
        flat = _zorn_terms_comps(component_mats(left, 8), component_mats(right, 8), mode)
    else:
        raise ExactnessError("unknown zorn schedule")
    return stack_components(flat, 256)


def schoolbook_matmul(algebra: str, left: list, right: list, mode: str = "int") -> list:
    dim = DIM[algebra]
    if algebra == "R":
        prod = gemm_mode(component_mats(left, 1)[0], component_mats(right, 1)[0], mode)
        return stack_components([prod])
    if algebra == "hurwitz":
        # 16 component products, then the doubled-Hurwitz /2.
        la = component_mats(left, 4)
        rb = component_mats(right, 4)
        # Literal Hamilton pairs (dest, sign, i, j), not derived from Howell-Lafon.
        pairs = (
            (0, 1, 0, 0), (0, -1, 1, 1), (0, -1, 2, 2), (0, -1, 3, 3),
            (1, 1, 0, 1), (1, 1, 1, 0), (1, 1, 2, 3), (1, -1, 3, 2),
            (2, 1, 0, 2), (2, -1, 1, 3), (2, 1, 2, 0), (2, 1, 3, 1),
            (3, 1, 0, 3), (3, 1, 1, 2), (3, -1, 2, 1), (3, 1, 3, 0),
        )
        acc = [zeros(len(left), len(right[0])) for _ in range(4)]
        for dest, sign, i, j in pairs:
            acc[dest] = mat_add(acc[dest], gemm_mode(la[i], rb[j], mode), sign)
        return stack_components(_hurwitz_from_lipschitz_components(acc))
    if algebra == "e8_zorn_mod256":
        la = component_mats(left, 8)
        rb = component_mats(right, 8)
        acc = [zeros(len(left), len(right[0])) for _ in range(8)]
        signs = {(i, j): 0 for i in range(8) for j in range(8)}
        dests = {(i, j): 0 for i in range(8) for j in range(8)}
        for dest, sign, i, j in ZORN_TERMS:
            signs[(i, j)] = sign
            dests[(i, j)] = dest
        for i in range(8):
            for j in range(8):
                prod = gemm_mode(la[i], rb[j], mode)
                sign = signs[(i, j)]
                if sign:
                    acc[dests[(i, j)]] = mat_add(acc[dests[(i, j)]], prod, sign)
        return stack_components(acc, 256)
    table = LAW_CL13 if algebra == "dirac_cl13" else LAW_CL06
    la = component_mats(left, dim)
    rb = component_mats(right, dim)
    acc = [zeros(len(left), len(right[0])) for _ in range(dim)]
    for i in range(dim):
        row = table[i]
        for j in range(dim):
            sign, dest = row[j]
            prod = gemm_mode(la[i], rb[j], mode)
            acc[dest] = mat_add(acc[dest], prod, sign)
    return stack_components(acc)


def alg_opt_matmul(algebra: str, left: list, right: list, mode: str) -> list:
    if algebra == "R":
        prod = gemm_mode(component_mats(left, 1)[0], component_mats(right, 1)[0], mode)
        return stack_components([prod])
    if algebra == "hurwitz":
        return opt_hurwitz(left, right, mode, "howell")
    if algebra == "dirac_cl13":
        return opt_dirac(left, right, mode)
    if algebra == "cl06":
        return opt_cl06(left, right, mode)
    if algebra == "e8_zorn_mod256":
        return opt_zorn(left, right, mode, "fused8")
    raise ExactnessError("unknown algebra")


# ---------------------------------------------------------------------------
# RNS: encode, pack, GEMM, mod, CRT, decode
# ---------------------------------------------------------------------------

def center_mod(value: int, modulus: int) -> int:
    r = value % modulus
    half = modulus // 2
    if modulus % 2 == 0:
        if r >= half:
            r -= modulus
    elif r > half:
        r -= modulus
    return r


def find_neg1_pair(p: int) -> tuple:
    for s in range(p):
        target = (-1 - (s * s % p)) % p
        root = sqrt_mod(target, p)
        if root is not None:
            return s, root
    raise ExactnessError("no s^2 + t^2 = -1")


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            require(i < m, "tonelli failed")
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def _mat_mod(mat: list, p: int) -> list:
    return [[v % p for v in row] for row in mat]


def invert_mod(mat: list, p: int) -> list:
    n = len(mat)
    aug = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(mat)]
    for col in range(n):
        piv = None
        for i in range(col, n):
            if aug[i][col] % p != 0:
                piv = i
                break
        require(piv is not None, "singular mod p")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = pow(aug[col][col], -1, p)
        for j in range(col, 2 * n):
            aug[col][j] = aug[col][j] * inv_p % p
        for i in range(n):
            if i == col or aug[i][col] % p == 0:
                continue
            factor = aug[i][col]
            for j in range(col, 2 * n):
                aug[i][j] = (aug[i][j] - factor * aug[col][j]) % p
    return [row[n:] for row in aug]


def hurwitz_block(coef: tuple, s: int, t: int, p: int) -> list:
    w, x, y, z = [c % p for c in coef]
    return [
        [(w + y * s - z * t) % p, (-x + y * t + z * s) % p],
        [(x + y * t + z * s) % p, (w - y * s + z * t) % p],
    ]


def hurwitz_decode_block(block: list, s: int, t: int, inv2: int, p: int) -> tuple:
    a = block[0][0] % p
    b = block[0][1] % p
    c = block[1][0] % p
    d = block[1][1] % p
    w = (a + d) * inv2 % p
    x = (c - b) * inv2 % p
    u = (a - d) * inv2 % p
    v = (b + c) * inv2 % p
    y = (-(s * u + t * v)) % p
    z = ((t * u - s * v)) % p
    # Matrix product matches Lipschitz. Doubled Hurwitz needs one more inv2.
    return tuple((coord * inv2) % p for coord in (w, x, y, z))


_HURWITZ_CACHE: dict = {}


def hurwitz_params(p: int) -> tuple:
    hit = _HURWITZ_CACHE.get(p)
    if hit is None:
        s, t = find_neg1_pair(p)
        require((s * s + t * t) % p == p - 1, "pair check")
        hit = (s, t, pow(2, -1, p))
        _HURWITZ_CACHE[p] = hit
    return hit


def _cl13_generators(a: int, b: int, p: int) -> list:
    iab = [[a % p, b % p], [b % p, (-a) % p]]
    gens = [
        _kron(_X2, _I2),
        _kron(_J2, _I2),
        _kron(_Z2, _J2),
        _kron(_Z2, iab),
    ]
    return [_mat_mod(g, p) for g in gens]


def _basis_from_gens(gens: list, p: int) -> list:
    rank = 1 << len(gens)
    d = len(gens[0])
    basis = [None] * rank
    basis[0] = _mat_mod(_eye(d), p)
    for mask in range(1, rank):
        bit = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << bit)
        basis[mask] = _mat_mod(_matmul_small(gens[bit], basis[rest]), p)
    return basis


def _change_from_basis(basis: list) -> list:
    d = len(basis[0])
    cols = []
    for mat in basis:
        cols.append([mat[r][c] for r in range(d) for c in range(d)])
    rank = len(basis)
    return [[cols[c][r] for c in range(rank)] for r in range(rank)]


_CL13_CACHE: dict = {}


def cl13_params(p: int) -> tuple:
    hit = _CL13_CACHE.get(p)
    if hit is None:
        a, b = find_neg1_pair(p)
        gens = _cl13_generators(a, b, p)
        basis = _basis_from_gens(gens, p)
        change = _change_from_basis(basis)
        inv = invert_mod(change, p)
        hit = (basis, inv)
        _CL13_CACHE[p] = hit
    return hit


def _combine_basis(basis: list, coef: tuple, p: int) -> list:
    d = len(basis[0])
    acc = zeros(d, d)
    for c, mat in zip(coef, basis):
        cc = c % p
        if cc == 0:
            continue
        for i in range(d):
            for j in range(d):
                acc[i][j] = (acc[i][j] + cc * mat[i][j]) % p
    return acc


def _apply_inv(flat: list, inv: list, p: int) -> tuple:
    out = []
    for row in inv:
        acc = 0
        for c, v in zip(row, flat):
            acc += c * v
        out.append(acc % p)
    return tuple(out)


def _pack_blocks(mat: list, block_of, block: int) -> list:
    n, k = shape_of(mat)
    big = zeros(block * n, block * k)
    for i in range(n):
        for j in range(k):
            tile = block_of(mat[i][j])
            for r in range(block):
                for c in range(block):
                    big[block * i + r][block * j + c] = tile[r][c]
    return big


def _unpack_blocks(big: list, n: int, m: int, block: int, decode) -> list:
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            tile = [big[block * i + r][block * j : block * j + block] for r in range(block)]
            row.append(decode(tile))
        out.append(row)
    return out


def encode_pack(algebra: str, mat: list, modulus: int) -> tuple:
    """Return (packed real matrix of centered residues, decode closure, block)."""
    mat = normalize_inputs(algebra, mat)
    if algebra == "R":
        n, k = shape_of(mat)
        packed = [[center_mod(mat[i][j][0], modulus) for j in range(k)] for i in range(n)]

        def decode(tile: list) -> tuple:
            return (tile[0][0] % modulus,)

        return packed, decode, 1
    if algebra == "hurwitz":
        s, t, inv2 = hurwitz_params(modulus)

        def block_of(entry: tuple) -> list:
            return hurwitz_block(entry, s, t, modulus)

        def decode(tile: list) -> tuple:
            return hurwitz_decode_block(tile, s, t, inv2, modulus)

        return _pack_blocks(mat, block_of, 2), decode, 2
    if algebra == "dirac_cl13":
        basis, inv = cl13_params(modulus)

        def block_of(entry: tuple) -> list:
            return _combine_basis(basis, entry, modulus)

        def decode(tile: list) -> tuple:
            flat = [tile[r][c] for r in range(4) for c in range(4)]
            return _apply_inv(flat, inv, modulus)

        return _pack_blocks(mat, block_of, 4), decode, 4
    if algebra == "cl06":
        inv8 = pow(CL06_INV_DEN, -1, modulus)

        def block_of(entry: tuple) -> list:
            raw = embed_cl06(tuple(c % modulus for c in entry))
            return _mat_mod(raw, modulus)

        def decode(tile: list) -> tuple:
            flat = [tile[r][c] % modulus for r in range(8) for c in range(8)]
            coef = []
            for i in range(64):
                acc = 0
                row = CL06_INV_NUM[i]
                for j, v in enumerate(flat):
                    rij = row[j]
                    if rij:
                        acc += rij * v
                coef.append((acc % modulus) * inv8 % modulus)
            return tuple(coef)

        return _pack_blocks(mat, block_of, 8), decode, 8
    if algebra == "e8_zorn_mod256":
        require(modulus == 256, "zorn native channel is mod 256")
        # Component path is handled by opt_zorn; pack is the identity on bytes.
        return component_mats(mat, 8), None, 1
    raise ExactnessError("unknown algebra")


def rns_matmul(
    algebra: str,
    left: list,
    right: list,
    bits: int = 64,
    mixed_radix: bool = False,
    crt: str = "garner",
    enforce_int32: bool = False,
    prime_powers: bool = False,
) -> list:
    """Full encode -> pack -> GEMM -> mod -> CRT -> decode.

    For e8_zorn_mod256 and bits <= 8 this is the native mod-256 product
    (one channel, no CRT). Wider `bits` certify the unreduced bilinear
    value and then reduce mod 256; that pool must hold the unreduced value.
    """
    left_n = normalize_inputs(algebra, left)
    right_n = normalize_inputs(algebra, right)
    n, k = shape_of(left_n)
    k2, m = shape_of(right_n)
    require(k == k2, "rns shape")
    if prime_powers and algebra in ("hurwitz", "dirac_cl13"):
        raise ExactnessError(
            "prime-power channels are local rings, not fields; "
            "Hurwitz and Dirac embeddings stay on odd primes"
        )
    if algebra == "e8_zorn_mod256" and bits <= 8:
        return opt_zorn(left_n, right_n, "int", "fused8")

    moduli, modulus = pool_for_output_bits(bits, mixed_radix, prime_powers)
    worst = k * TERM_FACTOR[algebra] * max(_max_entry(left_n), 1) * max(_max_entry(right_n), 1)
    # TERM_FACTOR * max * max * k is a sufficient bound. If the actual max is 0, product is 0.
    if _max_entry(left_n) == 0 or _max_entry(right_n) == 0:
        worst = 0
    else:
        worst = k * TERM_FACTOR[algebra] * _max_entry(left_n) * _max_entry(right_n)
    require(crt_holds(worst, modulus), "CRT pool cannot hold the worst-case accumulator")

    residues_mat = [[None] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            residues_mat[i][j] = []

    for p in moduli:
        if algebra == "e8_zorn_mod256":
            # Unreduced integer schedule, then one residue. Not the byte mask.
            packed_l = component_mats(left_n, 8)
            packed_r = component_mats(right_n, 8)
            # Reduce components mod p before the 32-term contraction.
            packed_l = [[center_mod(v, p) for v in row] for comp in packed_l for row in comp]
            # The comprehension above flattens. Rebuild per component.
            packed_l = [[[center_mod(v, p) for v in row] for row in comp] for comp in component_mats(left_n, 8)]
            packed_r = [[[center_mod(v, p) for v in row] for row in comp] for comp in component_mats(right_n, 8)]
            acc = [zeros(n, m) for _ in range(8)]
            for dest, sign, ii, jj in ZORN_TERMS:
                prod = gemm_mod(packed_l[ii], packed_r[jj], p, enforce_int32)
                for r in range(n):
                    for c in range(m):
                        acc[dest][r][c] = (acc[dest][r][c] + sign * prod[r][c]) % p
            for r in range(n):
                for c in range(m):
                    residues_mat[r][c].append(tuple(acc[t][r][c] for t in range(8)))
            continue
        packed_l, _decode, block = encode_pack(algebra, left_n, p)
        packed_r, decode, _block = encode_pack(algebra, right_n, p)
        # Center the packed entries (encode_pack already centers R; blocks are 0..p-1).
        packed_l = [[center_mod(v, p) for v in row] for row in packed_l]
        packed_r = [[center_mod(v, p) for v in row] for row in packed_r]
        prod = gemm_mod(packed_l, packed_r, p, enforce_int32)
        decoded = _unpack_blocks(prod, n, m, block, decode)
        for r in range(n):
            for c in range(m):
                residues_mat[r][c].append(decoded[r][c])

    crt_fn = crt_garner if crt == "garner" else crt_explicit
    out = []
    dim = DIM[algebra]
    for i in range(n):
        row = []
        for j in range(m):
            cols = residues_mat[i][j]
            coords = []
            for t in range(dim):
                residues = [cols[s][t] for s in range(len(moduli))]
                coords.append(crt_fn(residues, moduli))
            if algebra == "e8_zorn_mod256":
                row.append(tuple(v & 255 for v in coords))
            else:
                row.append(tuple(coords))
        out.append(row)
    return out


def _max_entry(mat: list) -> int:
    m = 0
    for row in mat:
        for entry in row:
            for v in entry:
                av = -v if v < 0 else v
                if av > m:
                    m = av
    return m


# ---------------------------------------------------------------------------
# Dispatch, feasibility, measurement
# ---------------------------------------------------------------------------

_MODE_FOR_METHOD = {
    "schoolbook": "int",
    "alg_opt": "int",
    "gauss12": "int",
    "packed_fp64": "fp64",
    "packed_fp32": "fp32",
    "ozaki_fp64": "ozaki64",
    "ozaki_fp32": "ozaki32",
    "two_slice_int8": "slice8",
    "int64_guarded": "int64",
    "mp_limb30": "limb30",
    "zorn_terms32": "int",
    "zorn_fused8": "int",
}


def run_method(method: str, algebra: str, left: list, right: list, **kwargs) -> list:
    require(method in METHODS, "unknown method")
    require(algebra in DIM, "unknown algebra")
    left_n = normalize_inputs(algebra, left)
    right_n = normalize_inputs(algebra, right)
    if method == "oracle":
        return oracle_matmul(algebra, left_n, right_n)
    if method == "gauss12":
        require(algebra == "hurwitz", "gauss12 is a hurwitz baseline")
        return opt_hurwitz(left_n, right_n, _MODE_FOR_METHOD["gauss12"], "gauss12")
    if method == "zorn_terms32":
        require(algebra == "e8_zorn_mod256", "zorn schedule")
        return opt_zorn(left_n, right_n, "int", "terms32")
    if method == "zorn_fused8":
        require(algebra == "e8_zorn_mod256", "zorn schedule")
        return opt_zorn(left_n, right_n, "int", "fused8")
    if method in ("rns_garner", "rns_explicit"):
        return rns_matmul(
            algebra,
            left_n,
            right_n,
            bits=kwargs.get("bits", 64),
            mixed_radix=kwargs.get("mixed_radix", False),
            crt="garner" if method == "rns_garner" else "explicit",
            enforce_int32=kwargs.get("enforce_int32", False),
            prime_powers=kwargs.get("prime_powers", False),
        )
    mode = _MODE_FOR_METHOD[method]
    if method == "schoolbook" or method == "mp_limb30":
        # mp_limb30 walks the schoolbook contraction with base-2^30 multiplies.
        use = "limb30" if method == "mp_limb30" else mode
        if method == "mp_limb30":
            use = "limb30"
        return schoolbook_matmul(algebra, left_n, right_n, use if method == "mp_limb30" else "int")
    return alg_opt_matmul(algebra, left_n, right_n, mode)


def feasibility(algebra: str, n: int, k: int, m: int, max_abs: int, b_out_request: int | None = None) -> dict:
    """Which exact methods can certify this shape. Not a latency model."""
    require(algebra in DIM, "unknown algebra")
    term = k * TERM_FACTOR[algebra] * max_abs * max_abs
    fp64_ok = term <= FP64_MAX and max_abs <= FP64_MAX
    fp32_ok = term <= FP32_MAX and max_abs <= FP32_MAX
    int64_ok = term <= INT64_MAX
    int32_component_ok = k * max_abs * max_abs <= INT32_MAX
    int32_fused_ok = (4 * k) * max_abs * max_abs <= INT32_MAX if algebra == "e8_zorn_mod256" else None
    pool_bits = None
    pool_ok = None
    if b_out_request is not None:
        try:
            _mods, modulus = pool_for_output_bits(b_out_request, False)
            pool_ok = crt_holds(term, modulus)
            pool_bits = floor_log2(modulus)
        except ExactnessError:
            pool_ok = False
    try:
        ozaki_beta(53, k if algebra != "cl06" else 8 * k)
        ozaki64 = True
    except ExactnessError:
        ozaki64 = False
    try:
        ozaki_beta(24, k if algebra != "cl06" else 8 * k)
        ozaki32 = True
    except ExactnessError:
        ozaki32 = False
    return {
        "algebra": algebra,
        "alg_mac_ratio": alg_mac_ratio(algebra),
        "negative_control": algebra == "R",
        "worst_abs_bound": term,
        "packed_fp64": fp64_ok,
        "packed_fp32": fp32_ok,
        "ozaki_fp64": ozaki64,
        "ozaki_fp32": ozaki32,
        "int64_guarded": int64_ok,
        "int32_component_channel": int32_component_ok,
        "int32_zorn_fused_inner4": int32_fused_ok,
        "two_slice_int8": max_abs <= ((1 << 16) - 1),
        "crt_request_bits": b_out_request,
        "crt_pool_floor_log2": pool_bits,
        "crt_pool_holds_bound": pool_ok,
        "mp_limb30": True,
        "schoolbook": True,
        "alg_opt": True,
    }


def measure_cpu(method: str, algebra: str, left: list, right: list, repeats: int = 3, **kwargs) -> dict:
    """CPU wall time only. Separate from alg_mac_ratio and crt_bit_range."""
    require(repeats >= 1, "repeats")
    run_method(method, algebra, left, right, **kwargs)
    samples = []
    for _ in range(repeats):
        t0 = time.perf_counter()
        run_method(method, algebra, left, right, **kwargs)
        samples.append((time.perf_counter() - t0) * 1000.0)
    samples.sort()
    mid = samples[len(samples) // 2]
    crt = None
    if method in ("rns_garner", "rns_explicit"):
        bits = kwargs.get("bits", 64)
        mods, modulus = pool_for_output_bits(bits, kwargs.get("mixed_radix", False))
        crt = {
            "regime": "I",
            "requested_bits": bits,
            "channels": len(mods),
            "floor_log2": floor_log2(modulus),
            "crt": "garner" if method == "rns_garner" else "explicit",
        }
    if algebra == "e8_zorn_mod256" and method in ("zorn_fused8", "zorn_terms32", "alg_opt"):
        crt = {"regime": "mod256", "requested_bits": 8, "channels": 1, "floor_log2": 8, "crt": "mask"}
    return {
        "method": method,
        "algebra": algebra,
        "alg_mac_ratio": alg_mac_ratio(algebra),
        "crt_bit_range": crt,
        "measured_wall_ms": mid,
        "device": "cpu_python",
        "gpu": False,
    }


# ---------------------------------------------------------------------------
# Cartan determinants and structural checks
# ---------------------------------------------------------------------------

_D4 = (
    (2, -1, 0, 0),
    (-1, 2, -1, -1),
    (0, -1, 2, 0),
    (0, -1, 0, 2),
)
_E8 = (
    (2, -1, 0, 0, 0, 0, 0, 0),
    (-1, 2, -1, 0, 0, 0, 0, 0),
    (0, -1, 2, -1, 0, 0, 0, 0),
    (0, 0, -1, 2, -1, 0, 0, 0),
    (0, 0, 0, -1, 2, -1, 0, -1),
    (0, 0, 0, 0, -1, 2, -1, 0),
    (0, 0, 0, 0, 0, -1, 2, 0),
    (0, 0, 0, 0, -1, 0, 0, 2),
)


def det_int(matrix: tuple) -> int:
    n = len(matrix)
    mat = [[_Fraction(v) for v in row] for row in matrix]
    det = _Fraction(1)
    for col in range(n):
        piv = None
        for i in range(col, n):
            if mat[i][col] != 0:
                piv = i
                break
        if piv is None:
            return 0
        if piv != col:
            mat[col], mat[piv] = mat[piv], mat[col]
            det = -det
        det *= mat[col][col]
        inv = mat[col][col]
        for i in range(col + 1, n):
            factor = mat[i][col] / inv
            if factor == 0:
                continue
            for j in range(col, n):
                mat[i][j] -= factor * mat[col][j]
    require(det.denominator == 1, "non-integral determinant")
    return int(det)


def structural_report() -> dict:
    d4 = det_int(_D4)
    e8 = det_int(_E8)
    require(d4 == 4, "det C_D4")
    require(e8 == 1, "det C_E8")
    # Unit and i^2 in the doubled Hurwitz coordinates.
    unit = (2, 0, 0, 0)
    imag = (0, 2, 0, 0)
    require(hurwitz_mul(unit, imag) == imag, "hurwitz unit")
    require(hurwitz_mul(imag, imag) == (-2, 0, 0, 0), "i^2 = -1")
    require(howell_lafon_mul(imag, (0, 0, 2, 0)) == lipschitz_mul(imag, (0, 0, 2, 0)), "HL element")
    require(gauss12_mul((1, 2, 3, 4), (5, -6, 7, -8)) == lipschitz_mul((1, 2, 3, 4), (5, -6, 7, -8)), "gauss12")
    # Non-associativity witness for Zorn, and associativity for the other three.
    def e(i: int) -> tuple:
        return tuple(1 if j == i else 0 for j in range(8))

    witness = None
    for i in range(8):
        for j in range(8):
            for t in range(8):
                ab = zorn_mul_int(e(i), e(j))
                left = zorn_mul_int(ab, e(t))
                right = zorn_mul_int(e(i), zorn_mul_int(e(j), e(t)))
                if left != right:
                    witness = (i, j, t)
                    break
            if witness:
                break
        if witness:
            break
    require(witness is not None, "expected a Zorn non-associativity witness")
    require(zorn_mul_int(e(0), e(1)) == zorn_mul_terms(e(0), e(1)), "term table drift")
    # Associativity samples.
    rng = LCG(9)
    for algebra, mul in (
        ("hurwitz", hurwitz_mul),
        ("dirac_cl13", lambda a, b: law_mul(LAW_CL13, a, b)),
        ("cl06", lambda a, b: law_mul(LAW_CL06, a, b)),
    ):
        for _ in range(5):
            a = _entry_signed(algebra, rng, 3)
            b = _entry_signed(algebra, rng, 3)
            c = _entry_signed(algebra, rng, 3)
            require(mul(mul(a, b), c) == mul(a, mul(b, c)), "associativity " + algebra)
    return {
        "cartan_d4_det": d4,
        "cartan_d4_det_mod2": d4 & 1,
        "cartan_e8_det": e8,
        "cartan_e8_det_mod2": e8 & 1,
        "d4_quadratic_form_degenerate_mod2": (d4 & 1) == 0,
        "e8_unimodular_mod2": (e8 & 1) == 1,
        "zorn_nonassociative_witness_basis": list(witness),
        "zorn_is_not_clifford": True,
        "spin6_embeds_in_m8z": CL06_INV_DEN != 0,
        "cl06_decode_denominator": CL06_INV_DEN,
        "dirac_decode_denominator": M2H_INV_DEN,
        "note": (
            "det C_D4 = 4 is 0 mod 2, so the D4 form is degenerate mod 2. "
            "det C_E8 = 1 is 1 mod 2, so E8 stays unimodular and Zorn(F2) is split simple. "
            "Zorn(Z/256Z) is non-associative. Hurwitz, Cl(1,3), and Cl(0,6) stay associative. "
            "Cl(0,6) embeds into M8(Z); the integer decoder divides by a power of two."
        ),
    }


# ---------------------------------------------------------------------------
# SRAM tile bank conflicts (separate from MAC ratio and CRT bits)
# ---------------------------------------------------------------------------

def sram_bank_conflicts(n: int, swizzle) -> tuple:
    """Max tiles on one bank for row, column, diagonal, anti-diagonal.

    swizzle(r, c) is the bank map. The result is a tile fact. It is not a
    multiply count and it is not a CRT width.
    """
    require(n > 1, "sram width")

    def axis_max(points) -> int:
        counts = {}
        for r, c in points:
            bank = swizzle(r, c) % n
            counts[bank] = counts.get(bank, 0) + 1
        return max(counts.values())

    row = axis_max((0, c) for c in range(n))
    col = axis_max((r, 0) for r in range(n))
    diag = axis_max((t, t) for t in range(n))
    anti = axis_max((t, (n - 1 - t) % n) for t in range(n))
    return (row, col, diag, anti)


def sram_tile_report() -> dict:
    xor32 = sram_bank_conflicts(32, lambda r, c: c ^ r)
    aff32 = sram_bank_conflicts(32, lambda r, c: c + 3 * r)
    aff31 = sram_bank_conflicts(31, lambda r, c: c + 2 * r)
    require(xor32 == (1, 1, 32, 32), "xor32 banks")
    require(aff32 == (1, 1, 4, 2), "affine32 banks")
    require(aff31 == (1, 1, 1, 1), "affine31 banks")
    conflict_free = 0
    for coeff in range(32):
        got = sram_bank_conflicts(32, lambda r, c, coeff=coeff: c + coeff * r)
        if got == (1, 1, 1, 1):
            conflict_free += 1
    require(conflict_free == 0, "even width affine cannot clear all four axes")
    worse = []
    gcd_products = []
    for coeff in range(1, 32, 2):
        got = sram_bank_conflicts(32, lambda r, c, coeff=coeff: c + coeff * r)
        g_diag = math_gcd(coeff + 1, 32)
        g_anti = math_gcd(coeff - 1, 32)
        require(got == (1, 1, g_diag, g_anti), "odd affine occupancy")
        require(g_diag * g_anti >= 8, "gcd product below 8")
        require(max(g_diag, g_anti) >= 4, "worse diagonal below 4")
        worse.append(max(g_diag, g_anti))
        gcd_products.append(g_diag * g_anti)
    require(min(worse) == 4, "pareto worse-diagonal")
    require(min(gcd_products) == 8, "pareto gcd product")
    for width in range(2, 65):
        free = sram_bank_conflicts(width, lambda r, c: c + 2 * r)
        if math_gcd(width, 6) == 1:
            require(free == (1, 1, 1, 1), "a=2 should be conflict-free")
        else:
            require(free != (1, 1, 1, 1), "a=2 should conflict")
    return {
        "axis_order": ["row", "col", "diag", "anti_diag"],
        "n32_xor": list(xor32),
        "n32_affine_c_plus_3r": list(aff32),
        "n31_affine_c_plus_2r": list(aff31),
        "n32_affine_conflict_free_count": conflict_free,
        "n32_odd_affine_worse_diagonal_min": min(worse),
        "n32_odd_affine_gcd_product_min": min(gcd_products),
        "a2_conflict_free_iff_gcd_n_6_eq_1": True,
        "separate_from_alg_mac_ratio": True,
        "separate_from_crt_bit_range": True,
    }


def metric_envelope() -> dict:
    """Algebraic MAC ratio kept apart from any measured wall-time ratio.

    The pairs below are the peer end-to-end cold batch-1 FP32 medians.
    This module did not time them and does not treat them as a MAC count.
    """
    pairs = (
        (64, 410, 524),
        (512, 2463, 2455),
        (1024, 19122, 19611),
    )
    external = []
    for n, school, hl8 in pairs:
        g = math_gcd(hl8, school)
        external.append(
            {
                "n": n,
                "school_fp32_ms": "%d.%03d" % (school // 1000, school % 1000),
                "hl8_fp32_ms": "%d.%03d" % (hl8 // 1000, hl8 % 1000),
                "hl8_over_school": "%d/%d" % (hl8 // g, school // g),
            }
        )
    return {
        "algebra": "hurwitz",
        "alg_mac_ratio": alg_mac_ratio("hurwitz"),
        "schoolbook_macs_per_nkm": SCHOOLBOOK_PER_NKM["hurwitz"],
        "optimized_macs_per_nkm": OPT_PER_NKM["hurwitz"],
        "crt_bit_range": None,
        "measured_wall_ms": None,
        "wall_measured_here": False,
        "external_source": "e2e cold batch-1 fp32 medians",
        "external_hl8_over_school_fp32": external,
    }


# ---------------------------------------------------------------------------
# Self-test
# ---------------------------------------------------------------------------

def _equal(a: list, b: list) -> bool:
    if len(a) != len(b):
        return False
    for ra, rb in zip(a, b):
        if len(ra) != len(rb):
            return False
        for xa, xb in zip(ra, rb):
            if tuple(xa) != tuple(xb):
                return False
    return True


def _mismatch(a: list, b: list) -> str:
    for i, (ra, rb) in enumerate(zip(a, b)):
        for j, (xa, xb) in enumerate(zip(ra, rb)):
            if tuple(xa) != tuple(xb):
                return "at %d,%d got %s expected %s" % (i, j, tuple(xa), tuple(xb))
    return "shape"


def _expect_match(method: str, algebra: str, left: list, right: list, oracle: list, **kwargs) -> None:
    got = run_method(method, algebra, left, right, **kwargs)
    require(_equal(got, oracle), "%s %s %s" % (method, algebra, _mismatch(got, oracle)))


def _expect_refuse(method: str, algebra: str, left: list, right: list, **kwargs) -> None:
    try:
        run_method(method, algebra, left, right, **kwargs)
    except ExactnessError:
        return
    raise ExactnessError("expected refusal from %s on %s" % (method, algebra))


def run_self_test() -> dict:
    structural = structural_report()
    limits = accumulator_limits()
    require(limits["k_max_signed_int32_lanes4_abs255"] == 8256, "K=8256")
    require(limits["k_max_unsigned_u32_lanes4_abs255_NOT_SAFE"] == 16512, "K=16512")
    require(limits["k_max_signed_int32_lanes4_abs127"] == 33286, "K=33286")
    require(limits["k_max_signed_int32_lanes1_abs255"] == 33025, "K=33025")
    require(limits["k_max_signed_int32_lanes1_centered125"] == 137438, "K=137438")
    tiles = sram_tile_report()
    require(SCHEMA_KEYS == ("alg_mac_ratio", "crt_bit_range", "measured_wall_ms"), "schema frozen")
    guard_int32(8256, 4, 255)
    refused = False
    try:
        guard_int32(8257, 4, 255)
    except ExactnessError:
        refused = True
    require(refused, "8257 must exceed signed int32")

    capacity = crt_capacity_report(1024)
    require(capacity["pool_odd_log2"] == "333.88", "odd pool log2")
    require(capacity["pool_mixed_256_log2"] == "341.88", "mixed pool log2")
    require(capacity["pool_odd_log2_digits6"] == "333.876873", "odd pool digits6 got %s" % capacity["pool_odd_log2_digits6"])
    require(capacity["pool_mixed_256_log2_digits6"] == "341.876873", "mixed pool digits6 got %s" % capacity["pool_mixed_256_log2_digits6"])
    powers = prime_power_pool()
    require(powers["mixed_256_log2_digits6"] == "362.827805", "prime-power mixed got %s" % powers["mixed_256_log2_digits6"])
    require(powers["odd_log2_digits6"] == "354.827805", "prime-power odd got %s" % powers["odd_log2_digits6"])
    require(powers["lift_log2_digits6"] == "20.950932", "lift got %s" % powers["lift_log2_digits6"])
    require(powers["mixed_256_floor_log2"] == 362, "prime-power floor")
    require(powers["max_balanced_residue"] == 125, "balanced residue")
    require(powers["with_lane_256_count"] == 54, "54 channels")
    require(powers["factor_8_inverse_on_lane_256"] is False, "lane 256 unpack")
    cl06_range = cl06_range_report()
    envelope = metric_envelope()
    require(envelope["alg_mac_ratio"] == "2/1", "hurwitz ratio")
    require(envelope["measured_wall_ms"] is None, "wall slot empty")
    for row in envelope["external_hl8_over_school_fp32"]:
        require(row["hl8_over_school"] != "2/1", "wall ratio collapsed into MAC ratio")
    for bits, row in capacity["nominal_counts_are_not_capacity"].items():
        require(row["largest_meets_target"], "nominal largest pool missed " + bits)
        require(not row["smallest_meets_target"], "nominal smallest pool unexpectedly fit " + bits)
    # Regime II at N=1024: 64 and 128 fit the odd pool; 180 and 256 do not, even mixed.
    for row in capacity["regime_II_rows"]:
        if row["b_in"] in (64, 128):
            require(row["fits_odd_prime_pool_333"], "regime II should fit " + row["algebra"])
        else:
            require(not row["fits_odd_prime_pool_333"], "regime II should overflow odd pool")
            require(not row["fits_mixed_256_pool_341"], "regime II should overflow mixed pool")
            require(not row["fits_prime_power_mixed_362"], "regime II should overflow prime-power pool")
    for row in capacity["regime_II_rows"]:
        if row["b_in"] in (64, 128):
            require(row["fits_prime_power_mixed_362"], "prime-power pool should hold " + row["algebra"])

    witness = crt_overshoot_witness()
    require(witness["garner_matches_explicit"], "CRT witness")
    require(witness["garner_final_mod_used"] is False, "garner mod flag")
    require(witness["modulus_bit_length"] == 136, "witness modulus width")
    require(witness["overshoot_bits"] > 0, "explicit CRT should overshoot")

    # Split roundtrip on a wide integer.
    wide = (1 << 180) - 3
    slices = split_matrix([[wide, -wide]], 25, _nslices(wide, 25))
    rebuilt = slices[0][0][0]
    base = 1 << 25
    for s in range(1, len(slices)):
        rebuilt += slices[s][0][0] * (base ** s)
    require(rebuilt == wide, "ozaki split roundtrip")
    require(mul_limb30(wide, wide + 5) == wide * (wide + 5), "limb mul")

    by_method = {name: {"cases": 0, "discrepancies": 0} for name in METHODS}
    refusals = 0

    def match(method: str, algebra: str, left: list, right: list, **kwargs) -> None:
        oracle = oracle_matmul(algebra, left, right)
        _expect_match(method, algebra, left, right, oracle, **kwargs)
        by_method[method]["cases"] += 1

    def refuse(method: str, algebra: str, left: list, right: list, **kwargs) -> None:
        nonlocal refusals
        _expect_refuse(method, algebra, left, right, **kwargs)
        refusals += 1

    # Signed and cancellation, every applicable baseline, small exact range.
    small_methods = (
        "schoolbook",
        "alg_opt",
        "packed_fp64",
        "packed_fp32",
        "ozaki_fp64",
        "ozaki_fp32",
        "two_slice_int8",
        "int64_guarded",
        "mp_limb30",
        "rns_garner",
        "rns_explicit",
    )
    shapes = {
        "R": (3, 3),
        "hurwitz": (3, 3),
        "dirac_cl13": (2, 2),
        "cl06": (2, 2),
        "e8_zorn_mod256": (3, 3),
    }
    for algebra, (n, _m) in shapes.items():
        left, right = sample_inputs(algebra, n, n, n, "signed", bound=4, seed=11 + n)
        for method in small_methods:
            kw = {}
            if method in ("rns_garner", "rns_explicit"):
                kw["bits"] = 64
            if algebra == "e8_zorn_mod256" and method in ("rns_garner", "rns_explicit"):
                kw["bits"] = 64
            match(method, algebra, left, right, **kw)
        if algebra == "hurwitz":
            match("gauss12", algebra, left, right)
        if algebra == "e8_zorn_mod256":
            match("zorn_terms32", algebra, left, right)
            match("zorn_fused8", algebra, left, right)
        # Rectangular negative-control slice for R only once.
    left, right = sample_inputs("R", 3, 2, 4, "signed", bound=6, seed=19)
    for method in small_methods:
        kw = {"bits": 64} if method in ("rns_garner", "rns_explicit") else {}
        match(method, "R", left, right, **kw)

    for algebra in ALGEBRAS:
        left, right = sample_inputs(algebra, 2, 2, 2, "cancellation", bound=5, seed=23)
        for method in ("schoolbook", "alg_opt", "packed_fp64", "ozaki_fp64", "mp_limb30", "rns_garner"):
            kw = {"bits": 64} if method == "rns_garner" else {}
            match(method, algebra, left, right, **kw)

    # Prime-power channels on ordinary integers and on Cl(0,6). Field embeddings refuse.
    left_pp, right_pp = sample_inputs("R", 2, 2, 2, "signed", bound=9, seed=77)
    match("rns_garner", "R", left_pp, right_pp, bits=64, prime_powers=True)
    match("rns_explicit", "R", left_pp, right_pp, bits=64, prime_powers=True)
    left_c, right_c = sample_inputs("cl06", 2, 2, 2, "signed", bound=3, seed=79)
    match("rns_garner", "cl06", left_c, right_c, bits=64, prime_powers=True)
    left_h, right_h = sample_inputs("hurwitz", 2, 2, 2, "signed", bound=4, seed=81)
    left_d, right_d = sample_inputs("dirac_cl13", 2, 2, 2, "signed", bound=2, seed=83)
    for algebra, left, right in (
        ("hurwitz", left_h, right_h),
        ("dirac_cl13", left_d, right_d),
    ):
        try:
            run_method("rns_garner", algebra, left, right, bits=64, prime_powers=True)
            raise ExactnessError("prime-power pool accepted " + algebra)
        except ExactnessError as exc:
            require("local rings" in str(exc), "wrong refusal for " + algebra)
            refusals += 1

    # Inclusive FP32 ceiling at the Cl(0,6) packed magnitude 64, inner width 4096.
    wide_ok = [[(64,) for _ in range(4096)]]
    wide_ok_b = [[(64,)] for _ in range(4096)]
    match("packed_fp32", "R", wide_ok, wide_ok_b)
    wide_bad = [[(65,) for _ in range(4096)]]
    wide_bad_b = [[(65,)] for _ in range(4096)]
    refuse("packed_fp32", "R", wide_bad, wide_bad_b)

    # FP64 boundary: K=2, each product 2^52, sum 2^53, still exact.
    b = 1 << 26
    left = [[(b,), (b,)]]
    right = [[(b,)], [(b,)]]
    match("packed_fp64", "R", left, right)
    match("ozaki_fp64", "R", left, right)
    match("schoolbook", "R", left, right)
    # One past the mantissa: partial products no longer exact in FP64.
    left_over = [[(b + 1,), (b + 1,)]]
    right_over = [[(b + 1,)], [(b + 1,)]]
    refuse("packed_fp64", "R", left_over, right_over)
    match("ozaki_fp64", "R", left_over, right_over)
    match("mp_limb30", "R", left_over, right_over)
    match("rns_garner", "R", left_over, right_over, bits=128)

    # FP32 boundary and refusal.
    p32 = 1 << 12
    match("packed_fp32", "R", [[(p32,)]], [[(p32,)]])
    refuse("packed_fp32", "R", [[(p32 + 1,)]], [[(p32 + 1,)]])
    match("ozaki_fp32", "R", [[(p32 + 1,)]], [[(p32 + 1,)]])

    # Signed negative product inside the FP64 window.
    match("packed_fp64", "R", [[(-(1 << 26),)]], [[(1 << 26,)]])

    # Huge cancellation: true sum is 0, partial products exceed FP64.
    huge = 1 << 40
    left_h = [[(huge,), (huge,)]]
    right_h = [[(huge,)], [(-huge,)]]
    match("oracle", "R", left_h, right_h)
    match("ozaki_fp64", "R", left_h, right_h)
    match("mp_limb30", "R", left_h, right_h)
    match("rns_garner", "R", left_h, right_h, bits=180)
    refuse("packed_fp64", "R", left_h, right_h)
    refuse("packed_fp32", "R", left_h, right_h)
    refuse("two_slice_int8", "R", left_h, right_h)

    # 180-bit inputs, N=2. Odd-prime and mixed pools must refuse. Ozaki and limbs match.
    wide_in = 1 << 179
    left_w = [[(wide_in, 0, 0, 0), (1, 1, 1, 1)]]
    right_w = [[(1, 1, 1, 1)], [(wide_in, 0, 0, 0)]]
    # (wide_in,0,0,0) is all-even when wide_in is even, valid Hurwitz.
    match("oracle", "hurwitz", left_w, right_w)
    match("alg_opt", "hurwitz", left_w, right_w)
    match("ozaki_fp64", "hurwitz", left_w, right_w)
    match("mp_limb30", "hurwitz", left_w, right_w)
    refuse("packed_fp64", "hurwitz", left_w, right_w)
    refuse("rns_garner", "hurwitz", left_w, right_w, bits=256)
    refuse("rns_garner", "hurwitz", left_w, right_w, bits=256, mixed_radix=True)
    refuse("two_slice_int8", "hurwitz", left_w, right_w)
    refuse("int64_guarded", "hurwitz", left_w, right_w)

    # int64 boundary.
    match("int64_guarded", "R", [[(1 << 31,)]], [[(1 << 31,)]])
    refuse("int64_guarded", "R", [[(1 << 32,)]], [[(1 << 32,)]])
    match("ozaki_fp64", "R", [[(1 << 32,)]], [[(1 << 32,)]])

    # Non-commuting 6 by 6 Hurwitz matrices: Howell-Lafon, Gauss-12, schoolbook, RNS.
    left6, right6 = sample_inputs("hurwitz", 6, 6, 6, "signed", bound=7, seed=41)
    oracle6 = oracle_matmul("hurwitz", left6, right6)
    for method in ("schoolbook", "alg_opt", "gauss12", "mp_limb30", "ozaki_fp64"):
        _expect_match(method, "hurwitz", left6, right6, oracle6)
        by_method[method]["cases"] += 1
    _expect_match("rns_garner", "hurwitz", left6, right6, oracle6, bits=64)
    by_method["rns_garner"]["cases"] += 1

    # Element-level embedding checks against the law, independent of matmul.
    rng = LCG(5)
    for _ in range(8):
        a = _entry_signed("dirac_cl13", rng, 4)
        b = _entry_signed("dirac_cl13", rng, 4)
        got = decode_m2h(m2h_mul(embed_m2h(a), embed_m2h(b)))
        require(got == law_mul(LAW_CL13, a, b), "dirac embedding")
        c = _entry_signed("cl06", rng, 3)
        d = _entry_signed("cl06", rng, 3)
        gotc = decode_cl06(_matmul_small(embed_cl06(c), embed_cl06(d)))
        require(gotc == law_mul(LAW_CL06, c, d), "cl06 embedding")

    # Mod-256 Zorn with negative inputs (normalized) and a fused-vs-terms check.
    left_z = [[tuple(-1 if t == 0 else 3 for t in range(8)) for _ in range(2)] for _ in range(2)]
    right_z = [[tuple(5 if t == 7 else -4 for t in range(8)) for _ in range(2)] for _ in range(2)]
    match("schoolbook", "e8_zorn_mod256", left_z, right_z)
    match("zorn_fused8", "e8_zorn_mod256", left_z, right_z)
    match("zorn_terms32", "e8_zorn_mod256", left_z, right_z)
    match("alg_opt", "e8_zorn_mod256", left_z, right_z)
    match("packed_fp64", "e8_zorn_mod256", left_z, right_z)
    match("rns_garner", "e8_zorn_mod256", left_z, right_z, bits=8)

    # Raw 255 centers to 4 on prime 251, so K=9000 stays inside signed int32.
    left_255 = [[(255,) for _ in range(9000)]]
    right_255 = [[(255,)] for _ in range(9000)]
    match("rns_garner", "R", left_255, right_255, bits=64, enforce_int32=True)
    # 125 is fixed by centering mod 251. One past 137438 overflows the guard.
    # The same panels still match the oracle when the guard is off.
    k_over = limits["k_max_signed_int32_lanes1_centered125"] + 1
    left_long = [[(125,) for _ in range(k_over)]]
    right_long = [[(125,)] for _ in range(k_over)]
    refuse("rns_garner", "R", left_long, right_long, bits=64, enforce_int32=True)
    match("rns_garner", "R", left_long, right_long, bits=128, enforce_int32=False)

    # Metric separation on one CPU sample. Wall time is not multiplied in.
    sample = measure_cpu("alg_opt", "R", [[(3,), (4,)]], [[(5,)], [(6,)]], repeats=2)
    require(set(SCHEMA_KEYS).issubset(sample.keys()), "schema keys")
    require(sample["alg_mac_ratio"] == "1/1", "R ratio")
    require(sample["crt_bit_range"] is None, "real baseline has no CRT range")
    require(sample["measured_wall_ms"] > 0.0, "wall sample")
    require(sample["gpu"] is False, "cpu module")
    for folded in ("composite_score", "folded_speedup", "score"):
        require(folded not in sample, "folded metric")

    total_cases = sum(row["cases"] for row in by_method.values())
    total_disc = sum(row["discrepancies"] for row in by_method.values())
    require(total_disc == 0, "discrepancies")
    require(total_cases > 40, "self-test too small")
    return {
        "status": "pass",
        "discrepancies": 0,
        "cases": total_cases,
        "refusals_checked": refusals,
        "by_method": by_method,
        "schema_keys": list(SCHEMA_KEYS),
        "metrics_folded": False,
        "catalog": algebra_catalog(),
        "accumulator_limits": limits,
        "crt_capacity": capacity,
        "crt_overshoot_witness": witness,
        "structural": structural,
        "sram_tile": tiles,
        "prime_power_pool": powers,
        "cl06_range": cl06_range,
        "metric_envelope": envelope,
        "consumer_fp64_note": CONSUMER_FP64_NOTE,
        "device": "cpu_python",
        "gpu_called": False,
        "strongest_real_baseline": OPT_NAME,
        "decode_denominators": {"cl06": CL06_INV_DEN, "dirac_cl13": M2H_INV_DEN},
    }


def main() -> int:
    try:
        report = run_self_test()
    except ExactnessError as exc:
        sys.stdout.write("status=fail\nreason=%s\n" % exc)
        return 1
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "exact_baselines_report.json")
    with open(path, "w", encoding="utf-8") as handle:
        json.dump(report, handle, indent=2, sort_keys=True)
        handle.write("\n")
    limits = report["accumulator_limits"]
    cap = report["crt_capacity"]
    over = report["crt_overshoot_witness"]
    lines = [
        "status=pass",
        "discrepancies=0",
        "cases=%d" % report["cases"],
        "refusals_checked=%d" % report["refusals_checked"],
        "algebras=%s" % ",".join(ALGEBRAS),
        "alg_mac_ratio_R=%s" % alg_mac_ratio("R"),
        "alg_mac_ratio_hurwitz=%s" % alg_mac_ratio("hurwitz"),
        "alg_mac_ratio_dirac_cl13=%s" % alg_mac_ratio("dirac_cl13"),
        "alg_mac_ratio_cl06=%s" % alg_mac_ratio("cl06"),
        "alg_mac_ratio_e8_zorn_mod256=%s" % alg_mac_ratio("e8_zorn_mod256"),
        "pool_odd_log2=%s" % cap["pool_odd_log2"],
        "pool_mixed_256_log2=%s" % cap["pool_mixed_256_log2"],
        "pool_odd_log2_digits6=%s" % cap["pool_odd_log2_digits6"],
        "pool_mixed_256_log2_digits6=%s" % cap["pool_mixed_256_log2_digits6"],
        "prime_power_odd_log2=%s" % report["prime_power_pool"]["odd_log2_digits6"],
        "prime_power_mixed_log2=%s" % report["prime_power_pool"]["mixed_256_log2_digits6"],
        "prime_power_lift_log2=%s" % report["prime_power_pool"]["lift_log2_digits6"],
        "prime_power_channels=%d" % report["prime_power_pool"]["with_lane_256_count"],
        "prime_power_floor=%d" % report["prime_power_pool"]["mixed_256_floor_log2"],
        "cl06_pack_l1=%d" % report["cl06_range"]["cl06_pack_l1"],
        "cl06_n512_fp32_product=%d" % report["cl06_range"]["n512_bmax8_product"],
        "prime_power_counts=%s" % ",".join(
            str(report["prime_power_pool"]["minimal_largest_counts"][str(bits)]["count"])
            for bits in (64, 128, 180, 256)
        ),
        "hurwitz_external_wall_ratios=%s" % ";".join(
            "%d:%s" % (row["n"], row["hl8_over_school"])
            for row in report["metric_envelope"]["external_hl8_over_school_fp32"]
        ),
        "crt_overshoot_bits=%d" % over["overshoot_bits"],
        "crt_witness_modulus_bit_length=%d" % over["modulus_bit_length"],
        "crt_witness_unreduced_bit_length=%d" % over["explicit_unreduced_bit_length"],
        "garner_digit_max_bit_length=%d" % over["garner_digit_max_bit_length"],
        "k_max_signed_int32_lanes4_abs255=%d" % limits["k_max_signed_int32_lanes4_abs255"],
        "k_max_unsigned_u32_NOT_SAFE=%d" % limits["k_max_unsigned_u32_lanes4_abs255_NOT_SAFE"],
        "k_max_signed_int32_lanes1_abs255=%d" % limits["k_max_signed_int32_lanes1_abs255"],
        "k_max_signed_int32_lanes1_centered125=%d" % limits["k_max_signed_int32_lanes1_centered125"],
        "sram_n32_xor=%s" % ",".join(str(v) for v in report["sram_tile"]["n32_xor"]),
        "sram_n32_affine_c_plus_3r=%s" % ",".join(str(v) for v in report["sram_tile"]["n32_affine_c_plus_3r"]),
        "sram_n31_affine_c_plus_2r=%s" % ",".join(str(v) for v in report["sram_tile"]["n31_affine_c_plus_2r"]),
        "cartan_d4_det=%d" % report["structural"]["cartan_d4_det"],
        "cartan_e8_det=%d" % report["structural"]["cartan_e8_det"],
        "cl06_decode_denominator=%d" % CL06_INV_DEN,
        "dirac_decode_denominator=%d" % M2H_INV_DEN,
        "gpu_called=false",
        "metrics_folded=false",
    ]
    sys.stdout.write("\n".join(lines) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
