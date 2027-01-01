#!/usr/bin/env python3
"""Stage-13 deletion of the bound-forming cuBLAS products.

Pure Python standard library. Integer and rational enclosures, double-double
outputs, and a multi-word Payne-Hanek reduction. Run:

    python3 -I -B stage13_complete_u2_toolkit.py
    python3 -I -O -B stage13_complete_u2_toolkit.py
    python3 -I -B -W error stage13_complete_u2_toolkit.py

The three runs print the same bytes. Failure raises SystemExit or ValueError.
"""

from __future__ import annotations

import hashlib
import math
from fractions import Fraction
from pathlib import Path


DIGIT_BITS = 38
REDUNDANT_BITS = 9
K_BLOCK_MAX = 131056
TILE_K = 128
TILE_STEP = (K_BLOCK_MAX // TILE_K) * TILE_K
TDPBSSD_K = 64
INT32_MAX = (1 << 31) - 1
STAGE_N = 152642
BETA = 17
SLICES = 6
SCALE_BITS = 220
SCALE = 1 << SCALE_BITS
CONST_PREC = 4096
EXP_DEGREE = 32
TRIG_TERMS = 24

# CUDA.md lines 209-213: 6 + 9 + 9 bound-forming products, plus one proposal.
CUBLAS_LINES = (
    ("bounds_second_model", "bounds/cell_polynomials.py:337", "real", 100),
    ("bounds_second_model", "bounds/second_model_suprema.py:349", "real", 100),
    ("bounds_second_model", "bounds/second_model_suprema.py:350", "real", 100),
    ("bounds_second_model", "bounds/second_model_suprema.py:366", "complex", 5000),
    ("bounds_second_model", "bounds/second_model_suprema.py:496", "complex", 2400),
    ("bounds_second_model", "bounds/second_model_suprema.py:500", "real", 10),
    ("holds", "holds/enclosures.py:58", "real", 49),
    ("holds", "holds/enclosures.py:304-305", "mixed", 98),
    ("holds", "holds/enclosures.py:330-331", "complex", 98),
    ("holds", "holds/enclosures.py:332", "real", 49),
    ("holds", "holds/enclosures.py:496", "real", 2401),
    ("holds", "holds/enclosures.py:509", "real", 2401),
    ("holds", "holds/enclosures.py:692", "real", 169),
    ("holds", "holds/enclosures.py:709-711", "real", 2401),
    ("holds", "holds/enclosures.py:741", "diagonal", 432000),
    ("cell_models", "models/cell_models.py:223", "real", 2500),
    ("cell_models", "models/cell_models.py:229", "real", 4),
    ("cell_models", "models/cell_models.py:231", "real", 4),
    ("cell_models", "models/cell_models.py:488", "real", 2500),
    ("cell_models", "models/cell_models.py:514", "real", 10201),
    ("cell_models", "models/cell_models.py:573", "real", 10201),
    ("cell_models", "models/cell_models.py:723", "real", 1200),
    ("cell_models", "models/cell_models.py:724", "real", 1200),
    ("cell_models", "models/cell_models.py:729", "real", 1200),
)
PROPOSAL_LINE = ("cell_models", "models/cell_models.py:362", "proposal", 0)


def check(cond, message):
    if not cond:
        raise SystemExit(message)


def floor_div(num, den):
    if den <= 0:
        raise ValueError("denominator must be positive")
    if num >= 0:
        return num // den
    return -(((-num) + den - 1) // den)


def ceil_div(num, den):
    if den <= 0:
        raise ValueError("denominator must be positive")
    if num >= 0:
        return (num + den - 1) // den
    return -((-num) // den)


def pow2_le(exp, num, den):
    """True when 2^exp * den <= num, for positive den and num."""
    if exp >= 0:
        return (den << exp) <= num
    return den <= (num << (-exp))


def floor_log2_ratio(num, den):
    if num <= 0 or den <= 0:
        raise ValueError("log2 requires positive arguments")
    exp = num.bit_length() - den.bit_length()
    if pow2_le(exp, num, den):
        while pow2_le(exp + 1, num, den):
            exp += 1
    else:
        while not pow2_le(exp, num, den):
            exp -= 1
    return exp


def ceil_log2_ratio(num, den):
    if num <= 0 or den <= 0:
        raise ValueError("log2 requires positive arguments")
    exp = floor_log2_ratio(num, den)
    if pow2_le(exp, num, den) and (
        (exp >= 0 and num == (den << exp)) or (exp < 0 and (num << (-exp)) == den)
    ):
        return exp
    return exp + 1


def pow2_at_least(num, den):
    """Smallest power of two, as a float, that is >= num/den. Zero if num <= 0."""
    if num <= 0:
        return 0.0
    return math.ldexp(1.0, ceil_log2_ratio(num, den))


def float_to_ratio(x):
    """Exact rational of a finite binary64 value."""
    if not isinstance(x, float) or not math.isfinite(x):
        raise ValueError("expected a finite binary64 value")
    if x == 0.0:
        return 0, 1
    sign = -1 if math.copysign(1.0, x) < 0.0 else 1
    mant, exp = math.frexp(abs(x))
    bits = int(math.ldexp(mant, 53))
    shift = exp - 53
    if shift >= 0:
        return sign * (bits << shift), 1
    return sign * bits, 1 << (-shift)


def ratio_err_pow2(left_num, left_den, right_num, right_den):
    """Power-of-two float >= |left - right|."""
    num = abs(left_num * right_den - right_num * left_den)
    den = abs(left_den * right_den)
    return pow2_at_least(num, den)


def nearest_int(fr):
    """Nearest integer to a Fraction. Halfway cases do not occur for these inputs."""
    if fr >= 0:
        return int(fr + Fraction(1, 2))
    return -int((-fr) + Fraction(1, 2))


def factorial(n):
    value = 1
    for k in range(2, n + 1):
        value *= k
    return value


_ENCL_CACHE = {}


def atan_recip_enclosure(a, prec):
    """Integer enclosure of atan(1/a) * 2^prec for integer a >= 2."""
    key = ("atan", a, prec)
    if key in _ENCL_CACHE:
        return _ENCL_CACHE[key]
    if a < 2:
        raise ValueError("atan reciprocal expects a >= 2")
    scale = 1 << prec
    lo = 0
    hi = 0
    power = a
    n = 0
    sign = 1
    while True:
        denom = (2 * n + 1) * power
        if denom > scale or n > prec:
            result = (lo - 2, hi + 2)
            _ENCL_CACHE[key] = result
            return result
        term_lo = scale // denom
        term_hi = (scale + denom - 1) // denom
        if sign > 0:
            lo += term_lo
            hi += term_hi
        else:
            lo -= term_hi
            hi -= term_lo
        nxt = power * a * a
        if nxt > scale and term_hi <= 1:
            result = (lo - 2, hi + 2)
            _ENCL_CACHE[key] = result
            return result
        power = nxt
        n += 1
        sign = -sign


def pi_enclosure(prec):
    """Machin enclosure of pi * 2^prec: 16 atan(1/5) - 4 atan(1/239)."""
    key = ("pi", prec)
    if key in _ENCL_CACHE:
        return _ENCL_CACHE[key]
    a_lo, a_hi = atan_recip_enclosure(5, prec)
    b_lo, b_hi = atan_recip_enclosure(239, prec)
    result = (16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo)
    _ENCL_CACHE[key] = result
    return result


def pi_enclosure_oracle(prec):
    """Independent enclosure: 4 (atan(1/2) + atan(1/3))."""
    key = ("pi2", prec)
    if key in _ENCL_CACHE:
        return _ENCL_CACHE[key]
    a_lo, a_hi = atan_recip_enclosure(2, prec)
    b_lo, b_hi = atan_recip_enclosure(3, prec)
    result = (4 * (a_lo + b_lo), 4 * (a_hi + b_hi))
    _ENCL_CACHE[key] = result
    return result


def ln2_enclosure(prec):
    """Series enclosure of ln(2) * 2^prec from sum 1/(n 2^n)."""
    key = ("ln2", prec)
    if key in _ENCL_CACHE:
        return _ENCL_CACHE[key]
    scale = 1 << prec
    lo = 0
    hi = 0
    n = 1
    while n <= prec + 2:
        base = scale >> n
        if base == 0:
            break
        lo += base // n
        hi += (base + n - 1) // n
        n += 1
    result = (lo - 2, hi + 2)
    _ENCL_CACHE[key] = result
    return result


def ln2_enclosure_artanh(prec):
    """Independent enclosure: ln(2) = 2 artanh(1/3)."""
    key = ("artanh", prec)
    if key in _ENCL_CACHE:
        return _ENCL_CACHE[key]
    scale = 1 << prec
    lo = 0
    hi = 0
    power = 3
    n = 0
    while n <= prec:
        denom = (2 * n + 1) * power
        if denom > scale:
            break
        lo += scale // denom
        hi += (scale + denom - 1) // denom
        n += 1
        power *= 9
    result = (2 * (lo - 2), 2 * (hi + 2))
    _ENCL_CACHE[key] = result
    return result


def exp_upper_7_20():
    """Rational upper bound of exp(7/20), from a positive series and a geometric tail."""
    n_terms = 24
    acc = Fraction(0)
    term = Fraction(1)
    x = Fraction(7, 20)
    for k in range(n_terms):
        if k:
            term *= x / k
        acc += term
    # For k >= 24, successive-term ratio <= x/24 < 1/2.
    next_term = term * x / n_terms
    return acc + next_term * 2


def prove_exp_constants():
    upper = exp_upper_7_20()
    check(upper < Fraction(3, 2), "exp(7/20) bound is not below 3/2")
    ln_lo, ln_hi = ln2_enclosure(CONST_PREC)
    unit = 1 << CONST_PREC
    check(Fraction(ln_hi, unit) < Fraction(7, 10), "ln2 upper bound is not below 7/10")
    check(Fraction(ln_lo, unit) > Fraction(1, 2), "ln2 lower bound collapsed")
    half = Fraction(ln_hi, unit) / 2
    check(half < Fraction(7, 20), "half ln2 is not inside the Taylor disk")
    art_lo, art_hi = ln2_enclosure_artanh(CONST_PREC)
    check(art_lo <= ln_hi and ln_lo <= art_hi, "ln2 series and artanh disagree")
    pi_lo, pi_hi = pi_enclosure(CONST_PREC)
    pi2_lo, pi2_hi = pi_enclosure_oracle(CONST_PREC)
    check(pi_lo <= pi2_hi and pi2_lo <= pi_hi, "Machin and two-atan pi disagree")
    # 15 decimal digits, the prefix shared with the binary64 constant.
    anchor = 3141592653589793
    ten = 10**15
    check(pi_lo * ten <= anchor * unit + unit and anchor * unit <= pi_hi * ten + ten,
          "pi enclosure misses the 15-digit prefix")
    rem_num = 3 * pow(7, EXP_DEGREE + 1)
    rem_den = 2 * factorial(EXP_DEGREE + 1) * pow(20, EXP_DEGREE + 1)
    check(rem_num * (1 << 120) < rem_den, "exp Taylor remainder is not below 2^(-120)")
    return upper


def exp_poly_enclosure(radius_int, scale, degree):
    """Horner enclosure of sum_{k=0}^{degree} x^k/k! for x = radius_int/scale.

    The returned integers are in units of `scale`.
    """
    lo = scale
    hi = scale
    for k in range(degree, 0, -1):
        den = k * scale
        products = (lo * radius_int, hi * radius_int)
        plo = floor_div(min(products), den)
        phi = ceil_div(max(products), den)
        lo = scale + plo
        hi = scale + phi
    return lo, hi


def exp_remainder_fraction(abs_x, degree):
    """Lagrange remainder bound exp(|x|) |x|^{d+1}/(d+1)! with exp(|x|) < 3/2."""
    return Fraction(3, 2) * (abs_x ** (degree + 1)) / factorial(degree + 1)


def trig_enclosures(radius_int, scale, n_terms):
    """Enclosures of sin(x) and cos(x), x = radius_int/scale, in units of scale."""
    x2_lo, x2_hi = floor_div(radius_int * radius_int, scale), ceil_div(radius_int * radius_int, scale)
    # cos: term starts at 1, recurrence *= -x^2 / ((2k+1)(2k+2)) but we build positive powers.
    c_lo, c_hi = scale, scale
    p_lo, p_hi = scale, scale
    sign = -1
    for k in range(n_terms):
        den = (2 * k + 1) * (2 * k + 2)
        a = min(p_lo * x2_lo, p_lo * x2_hi, p_hi * x2_lo, p_hi * x2_hi)
        b = max(p_lo * x2_lo, p_lo * x2_hi, p_hi * x2_lo, p_hi * x2_hi)
        q_lo = floor_div(floor_div(a, scale), den)
        q_hi = ceil_div(ceil_div(b, scale), den)
        if q_lo > q_hi:
            q_lo, q_hi = q_hi, q_lo
        p_lo, p_hi = q_lo, q_hi
        if sign < 0:
            c_lo -= q_hi
            c_hi -= q_lo
        else:
            c_lo += q_lo
            c_hi += q_hi
        sign = -sign
    # sin: term starts at x.
    s_lo, s_hi = radius_int, radius_int
    p_lo, p_hi = radius_int, radius_int
    sign = -1
    for k in range(n_terms):
        den = (2 * k + 2) * (2 * k + 3)
        a = min(p_lo * x2_lo, p_lo * x2_hi, p_hi * x2_lo, p_hi * x2_hi)
        b = max(p_lo * x2_lo, p_lo * x2_hi, p_hi * x2_lo, p_hi * x2_hi)
        q_lo = floor_div(floor_div(a, scale), den)
        q_hi = ceil_div(ceil_div(b, scale), den)
        if q_lo > q_hi:
            q_lo, q_hi = q_hi, q_lo
        p_lo, p_hi = q_lo, q_hi
        if sign < 0:
            s_lo -= q_hi
            s_hi -= q_lo
        else:
            s_lo += q_lo
            s_hi += q_hi
        sign = -sign
    return (s_lo, s_hi), (c_lo, c_hi)


def ratio_to_dd(num, den):
    """Split a rational into a non-overlapping binary64 pair and a rational error."""
    if num == 0:
        return 0.0, 0.0, 0, 1
    sign = 1 if num > 0 else -1
    mag = abs(num)
    exp = floor_log2_ratio(mag, den)
    # 53-bit nearest integer to mag/den / 2^{exp-52}.
    if exp >= 52:
        q = (mag + (den << (exp - 53))) // (den << (exp - 52))
    else:
        q = ((mag << (52 - exp)) + den // 2) // den
    if q >= (1 << 53):
        q >>= 1
        exp += 1
    if q < (1 << 52) and exp > -20000:
        # Subnormal or exact short integer: fall through with the raw q.
        pass
    hi = math.ldexp(float(sign * q), exp - 52)
    if exp >= 52:
        hi_num = sign * (q << (exp - 52))
        hi_den = 1
    else:
        hi_num = sign * q
        hi_den = 1 << (52 - exp)
    rem_num = num * hi_den - hi_num * den
    rem_den = den * hi_den
    if rem_num == 0:
        return hi, 0.0, 0, 1
    rsign = 1 if rem_num > 0 else -1
    rmag = abs(rem_num)
    rexp = floor_log2_ratio(rmag, rem_den)
    if rexp < -1200:
        return hi, 0.0, rmag, rem_den
    if rexp >= 52:
        rq = (rmag + (rem_den << (rexp - 53))) // (rem_den << (rexp - 52))
    else:
        rq = ((rmag << (52 - rexp)) + rem_den // 2) // rem_den
    if rq >= (1 << 53):
        rq >>= 1
        rexp += 1
    lo = math.ldexp(float(rsign * rq), rexp - 52)
    if rexp >= 52:
        lo_num = rsign * (rq << (rexp - 52))
        lo_den = 1
    else:
        lo_num = rsign * rq
        lo_den = 1 << (52 - rexp)
    sum_num = hi_num * lo_den + lo_num * hi_den
    sum_den = hi_den * lo_den
    err_num = abs(num * sum_den - sum_num * den)
    err_den = den * sum_den
    return hi, lo, err_num, err_den


def dd_rational(hi, lo):
    n1, d1 = float_to_ratio(hi)
    n2, d2 = float_to_ratio(lo)
    return n1 * d2 + n2 * d1, d1 * d2


class ConstantStore:
    def __init__(self, prec):
        self.prec = prec
        self.unit = 1 << prec
        self.ln_lo, self.ln_hi = ln2_enclosure(prec)
        self.art_lo, self.art_hi = ln2_enclosure_artanh(prec)
        self.pi_lo, self.pi_hi = pi_enclosure(prec)
        self.pi2_lo, self.pi2_hi = pi_enclosure_oracle(prec)
        check(self.art_lo <= self.ln_hi and self.ln_lo <= self.art_hi, "cached ln2 overlap")
        check(self.pi_lo <= self.pi2_hi and self.pi2_lo <= self.pi_hi, "cached pi overlap")


CONST = None


def constants():
    global CONST
    if CONST is None:
        CONST = ConstantStore(CONST_PREC)
    return CONST


def isolate_multiple(lo, hi):
    """Return k when every point of [lo, hi] rounds to k, else None."""
    if lo > hi:
        lo, hi = hi, lo
    k = nearest_int((lo + hi) / 2)
    half = Fraction(1, 2)
    if lo > k - half and hi < k + half:
        return k
    return None


def reduce_ln2(x):
    """Return k and a rational enclosure of r = x - k ln2, |r| <= ln2/2."""
    xn, xd = float_to_ratio(float(x))
    xfr = Fraction(xn, xd)
    prec = 512
    while prec <= 16384:
        ln_lo, ln_hi = ln2_enclosure(prec)
        unit = 1 << prec
        a = xfr * unit / ln_hi
        b = xfr * unit / ln_lo
        lo, hi = (a, b) if a <= b else (b, a)
        k = isolate_multiple(lo, hi)
        if k is not None:
            ka = Fraction(k * ln_lo, unit)
            kb = Fraction(k * ln_hi, unit)
            r_lo = xfr - max(ka, kb)
            r_hi = xfr - min(ka, kb)
            return k, r_lo, r_hi
        prec *= 2
    raise SystemExit("ln2 reduction did not isolate k")


def theorem_e(x):
    """Certified double-double exponential.

    Returns (k, m_hi, m_lo, err_bound) with
    |1 + m_hi + m_lo - exp(x) 2^{-k}| <= err_bound <= 2^{-96}
    for finite binary64 x, |x| <= 746. The value 1 + m_hi + m_lo approximates
    exp(x) 2^{-k} = exp(r), r = x - k ln 2.
    """
    xf = float(x)
    if not math.isfinite(xf) or abs(xf) > 746.0:
        raise ValueError("theoremE domain is |x| <= 746")
    if xf == 0.0:
        return 0, 0.0, 0.0, 0.0
    k, r_lo, r_hi = reduce_ln2(xf)
    check(r_lo >= Fraction(-7, 20) and r_hi <= Fraction(7, 20), "reduced exp argument left the disk")
    mid = (r_lo + r_hi) / 2
    radius = (r_hi - r_lo) / 2
    radius_int = nearest_int(mid * SCALE)
    mid_err = abs(Fraction(radius_int, SCALE) - mid)
    plo, phi = exp_poly_enclosure(radius_int, SCALE, EXP_DEGREE)
    rem = exp_remainder_fraction(abs(Fraction(radius_int, SCALE)), EXP_DEGREE)
    lip = Fraction(3, 2) * (radius + mid_err + Fraction(1, SCALE))
    spread = rem + lip
    exp_lo = Fraction(plo, SCALE) - spread
    exp_hi = Fraction(phi, SCALE) + spread
    m_lo = exp_lo - 1
    m_hi_r = exp_hi - 1
    centre = (m_lo + m_hi_r) / 2
    dd_hi, dd_lo, err_num, err_den = ratio_to_dd(centre.numerator, centre.denominator)
    dd_num, dd_den = dd_rational(dd_hi, dd_lo)
    # Distance from the double-double sum to either end of the m enclosure.
    left = ratio_err_pow2(dd_num, dd_den, m_lo.numerator, m_lo.denominator)
    right = ratio_err_pow2(dd_num, dd_den, m_hi_r.numerator, m_hi_r.denominator)
    err_bound = left if left >= right else right
    if err_num:
        conv = pow2_at_least(err_num, err_den)
        if conv > err_bound:
            err_bound = conv
    limit = math.ldexp(1.0, -96)
    if err_bound > limit:
        raise SystemExit("theoremE error bound exceeds 2^(-96)")
    return k, dd_hi, dd_lo, err_bound


def oracle_exp_scaled(x):
    """Fraction Taylor oracle using the artanh series for ln 2."""
    xn, xd = float_to_ratio(float(x))
    xfr = Fraction(xn, xd)
    prec = CONST_PREC
    art_lo, art_hi = ln2_enclosure_artanh(prec)
    unit = 1 << prec
    a = xfr * unit / art_hi
    b = xfr * unit / art_lo
    lo, hi = (a, b) if a <= b else (b, a)
    k = isolate_multiple(lo, hi)
    if k is None:
        raise SystemExit("oracle exp reduction failed")
    ka = Fraction(k * art_lo, unit)
    kb = Fraction(k * art_hi, unit)
    r_lo = xfr - max(ka, kb)
    r_hi = xfr - min(ka, kb)
    mid = (r_lo + r_hi) / 2
    acc = Fraction(0)
    term = Fraction(1)
    for n in range(EXP_DEGREE + 1):
        if n:
            term *= mid / n
        acc += term
    rem = exp_remainder_fraction(max(abs(r_lo), abs(r_hi)), EXP_DEGREE)
    lip = Fraction(3, 2) * (r_hi - r_lo) / 2
    return k, acc - rem - lip, acc + rem + lip


def limbs_from_int(value, limb_bits=32):
    if value < 0:
        raise ValueError("limb source must be non-negative")
    mask = (1 << limb_bits) - 1
    out = []
    while value:
        out.append(value & mask)
        value >>= limb_bits
    return out or [0]


def mul_limbs(mant, limbs, limb_bits=32):
    """Schoolbook product of a 53-bit significand by a multi-word integer."""
    mask = (1 << limb_bits) - 1
    acc = [0] * (len(limbs) + 3)
    for index, limb in enumerate(limbs):
        acc[index] += mant * limb
    out = []
    carry = 0
    for part in acc:
        part += carry
        out.append(part & mask)
        carry = part >> limb_bits
    while carry:
        out.append(carry & mask)
        carry >>= limb_bits
    total = 0
    for index, limb in enumerate(out):
        total += limb << (limb_bits * index)
    return total


def payne_hanek(x, pi_pair=None):
    """Multi-word pi/2 reduction.

    Returns (quadrant mod 4, r_hi, r_lo, err_bound). The exact reduced angle
    rho = x - q * pi/2 satisfies |rho| <= pi/4, q mod 4 = quadrant, and
    |(r_hi + r_lo) - rho| <= err_bound.
    """
    xf = float(x)
    if not math.isfinite(xf):
        raise ValueError("non-finite argument")
    if abs(xf) > 2.0**1000:
        raise ValueError("argument above 2^1000")
    if xf == 0.0:
        return {
            "quadrant": 0,
            "q": 0,
            "r_hi": 0.0,
            "r_lo": 0.0,
            "err_bound": 0.0,
            "rho_lo": Fraction(0),
            "rho_hi": Fraction(0),
            "quarter_hi": Fraction(1),
            "pi_pair": None,
        }
    if pi_pair is None:
        store = constants()
        pi_lo, pi_hi = store.pi_lo, store.pi_hi
        prec = store.prec
    else:
        pi_lo, pi_hi, prec = pi_pair
    unit = 1 << prec
    xn, xd = float_to_ratio(xf)
    xfr = Fraction(xn, xd)
    # Integer enclosure of (2/pi) * 2^prec. pi lives in units of 2^prec, so
    # (2/pi) * 2^prec = 2 * 2^{2 prec} / pi_int. Dividing only by one 2^prec
    # collapses the fraction and the quadrant.
    inv_lo = floor_div(2 * unit * unit, pi_hi)
    inv_hi = ceil_div(2 * unit * unit, pi_lo)
    if inv_lo > inv_hi:
        raise SystemExit("2/pi enclosure is inverted")
    mant_abs, shift_exp = math.frexp(abs(xf))
    mant = int(math.ldexp(mant_abs, 53))
    # xf = sign * mant * 2^{shift_exp-53}
    sign = -1 if xf < 0.0 else 1
    prod_lo = mul_limbs(mant, limbs_from_int(inv_lo))
    prod_hi = mul_limbs(mant, limbs_from_int(inv_hi))
    if prod_lo != mant * inv_lo or prod_hi != mant * inv_hi:
        raise SystemExit("multi-word product disagrees with the integer product")
    # x * (2/pi) = sign * (mant * inv) * 2^{shift_exp - 53 - prec}
    power = shift_exp - 53 - prec

    def endpoint(prod):
        coeff = sign * prod
        if power >= 0:
            return Fraction(coeff * (1 << power), 1)
        return Fraction(coeff, 1 << (-power))

    left = endpoint(prod_lo)
    right = endpoint(prod_hi)
    lo, hi = (left, right) if left <= right else (right, left)
    q = isolate_multiple(lo, hi)
    if q is None:
        # One refinement of pi is enough for every binary64 at or below 2^1000
        # that this checker evaluates; the public entry retries at 2*prec.
        raise SystemExit("Payne-Hanek did not isolate the quadrant")
    # rho = x - q * pi/2, pi/2 between pi_lo/(2 unit) and pi_hi/(2 unit).
    half_lo = Fraction(pi_lo, 2 * unit)
    half_hi = Fraction(pi_hi, 2 * unit)
    a = Fraction(q) * half_lo
    b = Fraction(q) * half_hi
    rho_lo = xfr - max(a, b)
    rho_hi = xfr - min(a, b)
    # The isolation |x * 2/pi - q| < 1/2 proves |rho| < pi/4 for the exact pi.
    quarter_hi = Fraction(pi_hi, 4 * unit)
    centre = (rho_lo + rho_hi) / 2
    dd_hi, dd_lo, err_num, err_den = ratio_to_dd(centre.numerator, centre.denominator)
    dd_num, dd_den = dd_rational(dd_hi, dd_lo)
    left = ratio_err_pow2(dd_num, dd_den, rho_lo.numerator, rho_lo.denominator)
    right = ratio_err_pow2(dd_num, dd_den, rho_hi.numerator, rho_hi.denominator)
    err_bound = left if left >= right else right
    if err_num:
        conv = pow2_at_least(err_num, err_den)
        if conv > err_bound:
            err_bound = conv
    return {
        "quadrant": q % 4,
        "q": q,
        "r_hi": dd_hi,
        "r_lo": dd_lo,
        "err_bound": err_bound,
        "rho_lo": rho_lo,
        "rho_hi": rho_hi,
        "quarter_hi": quarter_hi,
        "pi_pair": (pi_lo, pi_hi, prec),
    }


_PAYNE_CACHE = {}


def payne_hanek_tuple(x):
    """(quadrant mod 4, r_hi, r_lo, err_bound), widening pi if needed."""
    xf = float(x)
    key = xf.hex()
    cached = _PAYNE_CACHE.get(key)
    if cached is not None:
        return cached
    if xf == 0.0:
        detail = payne_hanek(0.0)
        result = ((0, 0.0, 0.0, 0.0), detail)
        _PAYNE_CACHE[key] = result
        return result
    prec = 1024 + max(0, int(math.frexp(abs(xf))[1]) + 128)
    last = None
    while prec <= 16384:
        try:
            detail = payne_hanek(x, pi_enclosure(prec) + (prec,))
        except SystemExit:
            prec *= 2
            continue
        if detail["rho_lo"] >= -detail["quarter_hi"] and detail["rho_hi"] <= detail["quarter_hi"]:
            result = (
                (
                    detail["quadrant"],
                    detail["r_hi"],
                    detail["r_lo"],
                    detail["err_bound"],
                ),
                detail,
            )
            _PAYNE_CACHE[key] = result
            return result
        last = detail
        prec *= 2
    if last is None:
        raise SystemExit("Payne-Hanek failed")
    raise SystemExit("reduced angle enclosure is not inside pi/4")


def _series_on_interval(mid, radius, kind):
    radius_int = nearest_int(mid * SCALE)
    mid_err = abs(Fraction(radius_int, SCALE) - mid)
    (s_lo, s_hi), (c_lo, c_hi) = trig_enclosures(radius_int, SCALE, TRIG_TERMS)
    # Next omitted term is smaller than |x|^{2*TRIG_TERMS} / (2*TRIG_TERMS)! .
    abs_x = abs(Fraction(radius_int, SCALE)) + mid_err + radius + Fraction(1, SCALE)
    tail = (abs_x ** (2 * TRIG_TERMS)) / factorial(2 * TRIG_TERMS)
    lip = radius + mid_err + Fraction(1, SCALE)
    if kind == "sin":
        lo = Fraction(s_lo, SCALE) - tail - lip
        hi = Fraction(s_hi, SCALE) + tail + lip
    else:
        lo = Fraction(c_lo, SCALE) - tail - lip
        hi = Fraction(c_hi, SCALE) + tail + lip
    return lo, hi


def sin_cos_of_rho(detail):
    rho_lo = detail["rho_lo"]
    rho_hi = detail["rho_hi"]
    mid = (rho_lo + rho_hi) / 2
    radius = (rho_hi - rho_lo) / 2
    sin_lo, sin_hi = _series_on_interval(mid, radius, "sin")
    cos_lo, cos_hi = _series_on_interval(mid, radius, "cos")
    return (sin_lo, sin_hi), (cos_lo, cos_hi)


def apply_quadrant(q, sin_pair, cos_pair, kind):
    quad = q % 4
    s_lo, s_hi = sin_pair
    c_lo, c_hi = cos_pair
    if kind == "sin":
        table = (
            (s_lo, s_hi),
            (c_lo, c_hi),
            (-s_hi, -s_lo),
            (-c_hi, -c_lo),
        )
    else:
        table = (
            (c_lo, c_hi),
            (-s_hi, -s_lo),
            (-c_hi, -c_lo),
            (s_lo, s_hi),
        )
    return table[quad]


def _finish_dd(lo, hi):
    centre = (lo + hi) / 2
    dd_hi, dd_lo, err_num, err_den = ratio_to_dd(centre.numerator, centre.denominator)
    dd_num, dd_den = dd_rational(dd_hi, dd_lo)
    left = ratio_err_pow2(dd_num, dd_den, lo.numerator, lo.denominator)
    right = ratio_err_pow2(dd_num, dd_den, hi.numerator, hi.denominator)
    err_bound = left if left >= right else right
    if err_num:
        conv = pow2_at_least(err_num, err_den)
        if conv > err_bound:
            err_bound = conv
    return dd_hi, dd_lo, err_bound, dd_num, dd_den


def o_sin(x):
    """Sine that stays reduced past |x| > 2^20. Never returns an open fallback."""
    pair, detail = payne_hanek_tuple(x)
    sin_pair, cos_pair = sin_cos_of_rho(detail)
    lo, hi = apply_quadrant(detail["q"], sin_pair, cos_pair, "sin")
    dd_hi, dd_lo, err_bound, _, _ = _finish_dd(lo, hi)
    return dd_hi, dd_lo, err_bound


def o_cos(x):
    """Cosine that stays reduced past |x| > 2^20. Never returns an open fallback."""
    pair, detail = payne_hanek_tuple(x)
    sin_pair, cos_pair = sin_cos_of_rho(detail)
    lo, hi = apply_quadrant(detail["q"], sin_pair, cos_pair, "cos")
    dd_hi, dd_lo, err_bound, _, _ = _finish_dd(lo, hi)
    return dd_hi, dd_lo, err_bound


def theorem_sc(x):
    """Sine and cosine for |x| <= 2^20.

    Returns (s_hi, s_lo, s_err, c_hi, c_lo, c_err). Each absolute error is at
    most 2^{-130} plus a relative 2^{-100} term, and at most 2^{-68} times the
    magnitude whenever the enclosure proves a positive lower bound.
    """
    xf = float(x)
    if not math.isfinite(xf) or abs(xf) > 2.0**20:
        raise ValueError("theoremSC domain is |x| <= 2^20")
    _, detail = payne_hanek_tuple(xf)
    sin_pair, cos_pair = sin_cos_of_rho(detail)
    s_lo, s_hi = apply_quadrant(detail["q"], sin_pair, cos_pair, "sin")
    c_lo, c_hi = apply_quadrant(detail["q"], sin_pair, cos_pair, "cos")
    s_hi_f, s_lo_f, s_err, _, _ = _finish_dd(s_lo, s_hi)
    c_hi_f, c_lo_f, c_err, _, _ = _finish_dd(c_lo, c_hi)
    return s_hi_f, s_lo_f, s_err, c_hi_f, c_lo_f, c_err, (s_lo, s_hi), (c_lo, c_hi)


def oracle_sin_cos(x):
    """Taylor oracle on a reduction that uses the two-atan pi enclosure."""
    xf = float(x)
    store_prec = max(CONST_PREC, 1024 + int(math.frexp(abs(xf))[1]))
    pi_lo, pi_hi = pi_enclosure_oracle(store_prec)
    detail = payne_hanek(xf, (pi_lo, pi_hi, store_prec))
    sin_pair, cos_pair = sin_cos_of_rho(detail)
    return detail, sin_pair, cos_pair


def enclosure_overlaps(a_lo, a_hi, b_lo, b_hi):
    return a_lo <= b_hi and b_lo <= a_hi


def relative_ok(err_bound, lo, hi):
    """True when err_bound <= 2^{-68} * lower magnitude, if the enclosure has one sign."""
    if lo > 0:
        lower = lo
    elif hi < 0:
        lower = -hi
    else:
        return None
    if lower == 0:
        return err_bound == 0.0
    err_num, err_den = float_to_ratio(err_bound) if err_bound else (0, 1)
    return Fraction(err_num, err_den) <= lower / (1 << 68)


# ---------------------------------------------------------------------------
# Residue plans, Theorem C, Kulisch width, symmetric Ozaki, AMX tiles.
# ---------------------------------------------------------------------------


def coprime_descending(candidates, count, avoid=()):
    kept = []
    blocked = tuple(avoid)
    for n in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(n, q) == 1 for q in blocked) and all(math.gcd(n, q) == 1 for q in kept):
            kept.append(n)
    return kept


def has_root_of_minus_one(modulus):
    return any((x * x + 1) % modulus == 0 for x in range(modulus))


REAL_MODULI = coprime_descending(range(256, 1, -1), 40)
SPLIT_MODULI = coprime_descending(
    [n for n in range(255, 2, -2) if has_root_of_minus_one(n)], 22
)
INERT_MODULI = coprime_descending(range(256, 1, -1), 18, avoid=SPLIT_MODULI)


def prefix_product(moduli, count):
    product = 1
    for modulus in moduli[:count]:
        product *= modulus
    return product


def choose_moduli(bits, complex_=False):
    """Exponent-aligned residue plan.

    Needs P >= 2^{B+9} + 2^{B-11}. The deletion entry point uses B >= 131.
    `complex_` False selects real kind-0 moduli. True selects the split/inert
    pair with the fewest channels.
    """
    if bits < 11 or bits > 248:
        raise ValueError("choose_moduli domain is 11 <= B <= 248")
    need = (1 << (bits + REDUNDANT_BITS)) + (1 << (bits + REDUNDANT_BITS - 20))
    if not complex_:
        for count in range(len(REAL_MODULI) + 1):
            if prefix_product(REAL_MODULI, count) >= need:
                return [(p, 0) for p in REAL_MODULI[:count]]
        raise ValueError("not enough real moduli")
    admissible = []
    for a in range(len(SPLIT_MODULI) + 1):
        for b in range(len(INERT_MODULI) + 1):
            product = prefix_product(SPLIT_MODULI, a) * prefix_product(INERT_MODULI, b)
            if product >= need:
                admissible.append((2 * a + 3 * b, a, b, product))
    if not admissible:
        raise ValueError("not enough complex moduli")
    _, a, b, _product = min(admissible)
    return [(p, 1) for p in SPLIT_MODULI[:a]] + [(p, 2) for p in INERT_MODULI[:b]]


def plan_product(bits, complex_=False):
    moduli = choose_moduli(bits, complex_)
    product = 1
    for modulus, _kind in moduli:
        product *= modulus
    channels = sum(kind + 1 for _modulus, kind in moduli)
    need = (1 << (bits + REDUNDANT_BITS)) + (1 << (bits - 11))
    return moduli, product, channels, need


def crt_signed(residues, moduli):
    modulus = 1
    for prime in moduli:
        modulus *= prime
    total = 0
    for residue, prime in zip(residues, moduli):
        cofactor = modulus // prime
        total += int(residue) * cofactor * pow(int(cofactor % prime), -1, prime)
    value = total % modulus
    if value > modulus // 2:
        value -= modulus
    return value, modulus


def crt_dot(xs, ys, moduli):
    residues = []
    for prime in moduli:
        acc = 0
        for left, right in zip(xs, ys):
            acc = (acc + (int(left) % prime) * (int(right) % prime)) % prime
        residues.append(acc)
    return crt_signed(residues, moduli)


def euclidean_norm_sq(xs):
    return sum(int(a) * int(a) for a in xs)


def cauchy_inside(xs, ys, modulus):
    half = modulus // 2
    return euclidean_norm_sq(xs) * euclidean_norm_sq(ys) < half * half


def rns_dot(xs, ys, moduli):
    """Exact dot, or ValueError when the Cauchy gate ||x||_2 ||y||_2 < P/2 fails."""
    value, modulus = crt_dot(xs, ys, moduli)
    if not cauchy_inside(xs, ys, modulus):
        raise ValueError("Cauchy bound is outside (-P/2, P/2)")
    exact = sum(int(a) * int(b) for a, b in zip(xs, ys))
    if value != exact:
        raise SystemExit("Cauchy gate passed but the residue dot is not exact")
    return value, modulus


def deletion_dot(xs, ys, bits):
    """Bound-line replacement. Refuses B < 131 and refuses a failed Cauchy gate."""
    if bits < 131:
        raise ValueError("deletion plan requires B >= 131")
    moduli = [p for p, _kind in choose_moduli(bits, False)]
    return rns_dot(xs, ys, moduli)


def theorem_c(values, grain):
    """Dropped-bit enclosure. True sum lies in centre + [-J(G-1), J(G-1)]."""
    if grain < 1:
        raise ValueError("grain must be positive")
    centre_digits = 0
    dropped = 0
    for entry in values:
        quot = int(entry) // grain
        rho = int(entry) - quot * grain
        centre_digits += quot
        dropped += rho
    centre = grain * centre_digits
    radius = len(values) * (grain - 1)
    total = centre + dropped
    return {
        "centre": centre,
        "dropped": dropped,
        "radius": radius,
        "lo": centre - radius,
        "hi": centre + radius,
        "total": total,
    }


def balanced(value, modulus):
    residue = value % modulus
    if residue > modulus // 2:
        residue -= modulus
    return residue


def kulisch_report():
    big = ((1 << 53) - 1) ** 2 << 4090
    check(big == (1 << 4196) - (1 << 4144) + (1 << 4090), "max product integer")
    total = big << 24
    check(total == (1 << 4220) - (1 << 4168) + (1 << 4114), "J=2^24 sum")
    check(total < (1 << 4220), "sum is not below 2^4220")
    check(total > (1 << 4219), "sum does not force a 4221-bit signed modulus")
    check((1 << 4221) > 2 * total, "2^4221 does not cover the signed sum")
    check((1 << 4220) < 2 * total, "2^4220 was accepted as a signed modulus")
    shift = big.bit_length() - 131
    check((big >> shift) == ((big + 1) >> shift), "131-bit window separates the unit")
    check(big != big + 1, "unit collapse source")
    return {
        "max_product": big,
        "sum": total,
        "shift": shift,
        "modulus_bits": 4221,
    }


def stage13_floor():
    value = STAGE_N * (10**21)
    return {
        "value": value,
        "bits": value.bit_length(),
        "n_bits": STAGE_N.bit_length(),
        "scale_bits": (10**21).bit_length(),
    }


def slice_matrix(rows, beta, slices):
    mask = (1 << beta) - 1
    parts = [[[0 for _ in row] for row in rows] for _ in range(slices)]
    for i, row in enumerate(rows):
        for j, entry in enumerate(row):
            sign = 1 if entry >= 0 else -1
            mag = abs(int(entry))
            for t in range(slices):
                parts[t][i][j] = sign * (mag & mask)
                mag >>= beta
            if mag:
                raise ValueError("entry does not fit in the slice budget")
    return parts


def transpose(rows):
    if not rows:
        return []
    return [[rows[i][j] for i in range(len(rows))] for j in range(len(rows[0]))]


def gemm_int(left, right):
    if not left:
        return []
    m = len(left)
    k = len(left[0])
    n = len(right[0])
    out = [[0 for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            acc = 0
            for t in range(k):
                acc += left[i][t] * right[t][j]
            out[i][j] = acc
    return out


def gemm_float_exact(left, right):
    """Classical sum of products. Exact when every subset sum fits in (-2^53, 2^53)."""
    if not left:
        return []
    m = len(left)
    k = len(left[0])
    n = len(right[0])
    out = [[0 for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            acc = 0.0
            for t in range(k):
                acc += float(left[i][t]) * float(right[t][j])
            rounded = int(acc)
            if float(rounded) != acc:
                raise SystemExit("binary64 slice gemm is not an integer")
            out[i][j] = rounded
    return out


def add_scaled(acc, mat, scale):
    for i in range(len(mat)):
        for j in range(len(mat[0])):
            acc[i][j] += scale * mat[i][j]


def symmetric_ozaki(rows, beta=BETA, slices=SLICES, use_float=False):
    """AA^T by the upper triangle of slice products plus M + M^T.

    Returns (gram, width_k_calls). Diagonal slices are added once.
    The float path multiplies slice digits only. A raw Stage-13 entry is wider
    than 53 bits, so it is never converted to binary64 before the slice.
    """
    parts = slice_matrix(rows, beta, slices)
    m = len(rows)
    acc = [[0 for _ in range(m)] for _ in range(m)]
    calls = 0
    multiply = gemm_float_exact if use_float else gemm_int
    for i in range(slices):
        for j in range(i, slices):
            product = multiply(parts[i], transpose(parts[j]))
            calls += 1
            scale = 1 << (beta * (i + j))
            if i == j:
                add_scaled(acc, product, scale)
            else:
                add_scaled(acc, product, scale)
                add_scaled(acc, transpose(product), scale)
    return acc, calls


def general_ozaki(left, right, beta=BETA, slices=SLICES):
    """Full i, j schedule. s^2 width-K products."""
    a_parts = slice_matrix(left, beta, slices)
    b_parts = slice_matrix(transpose(right), beta, slices)
    # b_parts slices rows of B^T, so transpose each slice back to B's shape.
    b_cols = [transpose(part) for part in b_parts]
    m = len(left)
    n = len(right[0])
    acc = [[0 for _ in range(n)] for _ in range(m)]
    calls = 0
    for i in range(slices):
        for j in range(slices):
            product = gemm_int(a_parts[i], b_cols[j])
            calls += 1
            add_scaled(acc, product, 1 << (beta * (i + j)))
    return acc, calls


def concat_inner(first, second):
    """Place two m-by-k slices side by side: m by 2k."""
    return [first[i] + second[i] for i in range(len(first))]


def stack_inner(first, second):
    """Place two k-by-n slices on top of each other: 2k by n."""
    return first + second


def general_concat(left, right, beta=BETA, slices=SLICES):
    """Diagonal width-K gems plus off-diagonal width-2K gems.

    concat(L_i, L_j) * stack(R_j, R_i) = L_i R_j + L_j R_i.
    """
    a_parts = slice_matrix(left, beta, slices)
    b_parts = [transpose(part) for part in slice_matrix(transpose(right), beta, slices)]
    m = len(left)
    n = len(right[0])
    acc = [[0 for _ in range(n)] for _ in range(m)]
    calls = 0
    wide = 0
    for i in range(slices):
        product = gemm_int(a_parts[i], b_parts[i])
        calls += 1
        add_scaled(acc, product, 1 << (beta * (i + i)))
        for j in range(i + 1, slices):
            product = gemm_int(
                concat_inner(a_parts[i], a_parts[j]),
                stack_inner(b_parts[j], b_parts[i]),
            )
            calls += 1
            wide += 1
            add_scaled(acc, product, 1 << (beta * (i + j)))
    return acc, calls, wide


def exact_gram(rows):
    return gemm_int(rows, transpose(rows))


def exact_product(left, right):
    return gemm_int(left, right)


def amx_tdpbssd_schedule(length, step=TILE_STEP, tile_k=TDPBSSD_K):
    """Tile a K-loop for AMX-INT8 tdpbssd.

    Each launched span is padded to a multiple of 64 and stays <= `step`.
    The signed corner (-128)*(-128) accumulated `step` times fits in int32.
    """
    if step % tile_k != 0:
        raise ValueError("tile step must be a multiple of the tdpbssd K tile")
    tiles = []
    offset = 0
    while offset < length:
        raw = min(step, length - offset)
        padded = ((raw + tile_k - 1) // tile_k) * tile_k
        if padded > step:
            raise SystemExit("padded tdpbssd tile exceeds the int32 span")
        if padded * 128 * 128 > INT32_MAX:
            raise SystemExit("tdpbssd tile overflows int32")
        tiles.append((offset, raw, padded))
        offset += raw
    return tiles


def dot_int8_tiled(xs, ys, step=TILE_STEP):
    tiles = amx_tdpbssd_schedule(len(xs), step=step)
    total = 0
    for offset, raw, _padded in tiles:
        partial = 0
        for index in range(raw):
            partial += xs[offset + index] * ys[offset + index]
        if partial > INT32_MAX or partial < -INT32_MAX - 1:
            raise SystemExit("int8 partial left int32")
        total += partial
    return total, len(tiles)


def fp64_dot(xs, ys):
    acc = 0.0
    for left, right in zip(xs, ys):
        acc += float(left) * float(right)
    return acc


def inertia_panels(shift_num, shift_den):
    """Two one-pivot Schur panels. Binary64 flips both signs. The integer panel does not."""
    large = 1 << 27
    eight_x = [large, large, 1, 1, 1, large, large, 1]
    eight_y = [large, large, -1, -1, -1, -large, -large, 1]
    six_x = [large, large, 1, large, large, 1]
    six_y = [large, large, 3, -large, -large, -1]
    exact8 = sum(a * b for a, b in zip(eight_x, eight_y))
    exact6 = sum(a * b for a, b in zip(six_x, six_y))
    fp8 = fp64_dot(eight_x, eight_y)
    fp6 = fp64_dot(six_x, six_y)
    # Ozaki on the same vectors, two slices of 17 bits cover 2^27.
    oz8, calls8 = general_ozaki([eight_x], [[v] for v in eight_y], beta=17, slices=2)
    oz6, calls6 = general_ozaki([six_x], [[v] for v in six_y], beta=17, slices=2)
    shift_float = ratio_to_dd(shift_num, shift_den)[0]
    certified = (exact8, exact6)
    floating = (fp8, fp6)
    unshifted_signs = []
    certified_signs = []
    floating_signs = []
    for exact, fp in zip(certified, floating):
        unshifted_signs.append(1 if exact > 0 else -1 if exact < 0 else 0)
        exact_shift = exact * shift_den + shift_num
        certified_signs.append(1 if exact_shift > 0 else -1 if exact_shift < 0 else 0)
        fp_shift = fp + shift_float
        floating_signs.append(1 if fp_shift > 0.0 else -1 if fp_shift < 0.0 else 0)
    flips = sum(a != b for a, b in zip(certified_signs, floating_signs))
    certified_flips = sum(a != b for a, b in zip(unshifted_signs, certified_signs))
    return {
        "exact8": exact8,
        "exact6": exact6,
        "fp8": fp8,
        "fp6": fp6,
        "oz8": oz8[0][0],
        "oz6": oz6[0][0],
        "calls8": calls8,
        "calls6": calls6,
        "certified_signs": certified_signs,
        "floating_signs": floating_signs,
        "fp64_flips": flips,
        "certified_flips": certified_flips,
        "shift_float": shift_float,
    }


def two_sum(a, b):
    total = a + b
    other = total - a
    err = (a - (total - other)) + (b - other)
    return total, err


def split_word(a):
    factor = float((1 << 27) + 1)
    c = factor * a
    hi = c - (c - a)
    return hi, a - hi


def two_prod(a, b):
    product = a * b
    a_hi, a_lo = split_word(a)
    b_hi, b_lo = split_word(b)
    err = ((a_hi * b_hi - product) + a_hi * b_lo + a_lo * b_hi) + a_lo * b_lo
    return product, err


def dd_add(ah, al, bh, bl):
    total, err = two_sum(ah, bh)
    low, low_err = two_sum(al, bl)
    err2 = err + low
    hi, lo = two_sum(total, err2)
    lo += low_err
    return two_sum(hi, lo)


def dd_sub(ah, al, bh, bl):
    return dd_add(ah, al, -bh, -bl)


def dd_mul(ah, al, bh, bl):
    product, err = two_prod(ah, bh)
    err += ah * bl
    err += al * bh
    err += al * bl
    return two_sum(product, err)


def dd_div(ah, al, bh, bl):
    quot = ah / bh
    ph, pl = dd_mul(quot, 0.0, bh, bl)
    rh, rl = dd_sub(ah, al, ph, pl)
    quot2 = (rh + rl) / bh
    return dd_add(quot, 0.0, quot2, 0.0)


def dd_ldexp(hi, lo, exp):
    return math.ldexp(hi, exp), math.ldexp(lo, exp)


def scale_pair(x, y):
    magnitude = abs(x) if abs(x) >= abs(y) else abs(y)
    if magnitude == 0.0:
        return x, y, 0
    _mant, exp = math.frexp(magnitude)
    return math.ldexp(x, -exp), math.ldexp(y, -exp), exp


def smith_dd(a, b, c, d):
    """Scaled Smith division in double-double. Returns ((re_hi, re_lo), (im_hi, im_lo))."""
    if c == 0.0 and d == 0.0:
        raise ValueError("complex division by zero")
    a_s, b_s, exp_num = scale_pair(a, b)
    c_s, d_s, exp_den = scale_pair(c, d)
    if abs(c_s) >= abs(d_s):
        r_hi, r_lo = dd_div(d_s, 0.0, c_s, 0.0)
        den_hi, den_lo = dd_add(c_s, 0.0, *dd_mul(r_hi, r_lo, d_s, 0.0))
        re_n = dd_add(a_s, 0.0, *dd_mul(r_hi, r_lo, b_s, 0.0))
        im_n = dd_sub(b_s, 0.0, *dd_mul(r_hi, r_lo, a_s, 0.0))
    else:
        r_hi, r_lo = dd_div(c_s, 0.0, d_s, 0.0)
        den_hi, den_lo = dd_add(d_s, 0.0, *dd_mul(r_hi, r_lo, c_s, 0.0))
        re_n = dd_add(b_s, 0.0, *dd_mul(r_hi, r_lo, a_s, 0.0))
        im_n = dd_sub(*dd_mul(r_hi, r_lo, b_s, 0.0), a_s, 0.0)
    re = dd_div(*re_n, den_hi, den_lo)
    im = dd_div(*im_n, den_hi, den_lo)
    return dd_ldexp(*re, exp_num - exp_den), dd_ldexp(*im, exp_num - exp_den)


def exact_complex_quotient(a, b, c, d):
    an, ad = float_to_ratio(a)
    bn, bd = float_to_ratio(b)
    cn, cd = float_to_ratio(c)
    dn, dd = float_to_ratio(d)
    ar, br, cr, dr = Fraction(an, ad), Fraction(bn, bd), Fraction(cn, cd), Fraction(dn, dd)
    den = cr * cr + dr * dr
    if den == 0:
        raise ValueError("complex division by zero")
    re = (ar * cr + br * dr) / den
    im = (br * cr - ar * dr) / den
    return re, im


def ulp_exponent(value):
    """floor(log2(|value|)) - 52 for a non-zero Fraction, else the subnormal ulp."""
    if value == 0:
        return -1074
    mag = abs(value)
    return floor_log2_ratio(abs(mag.numerator), mag.denominator) - 52


def complex_quotient(a, b, c, d):
    """Certified enclosure of (a+bi)/(c+di) by scaled Smith division.

    The error is the exact distance to the rational quotient, returned as a
    power-of-two bound on each part. The bound is compared with the binary64
    ulp of that part.
    """
    (re_hi, re_lo), (im_hi, im_lo) = smith_dd(a, b, c, d)
    re_exact, im_exact = exact_complex_quotient(a, b, c, d)
    re_num, re_den = dd_rational(re_hi, re_lo)
    im_num, im_den = dd_rational(im_hi, im_lo)
    re_err = ratio_err_pow2(re_num, re_den, re_exact.numerator, re_exact.denominator)
    im_err = ratio_err_pow2(im_num, im_den, im_exact.numerator, im_exact.denominator)
    return {
        "re": (re_hi, re_lo),
        "im": (im_hi, im_lo),
        "re_err": re_err,
        "im_err": im_err,
        "re_ulp_exp": ulp_exponent(re_exact),
        "im_ulp_exp": ulp_exponent(im_exact),
        "re_exact": re_exact,
        "im_exact": im_exact,
    }


def julia_sha256():
    path = Path(__file__).resolve().with_name("SymmetricOzakiSchur.jl")
    data = path.read_bytes()
    return hashlib.sha256(data).hexdigest()


def count_groups():
    groups = {"bounds_second_model": 0, "cell_models": 0, "holds": 0}
    for stage, _site, _kind, _length in CUBLAS_LINES:
        groups[stage] += 1
    return groups


def main():
    prove_exp_constants()
    groups = count_groups()
    check(groups["bounds_second_model"] == 6, "bounds_second_model count")
    check(groups["cell_models"] == 9, "cell_models bound count")
    check(groups["holds"] == 9, "holds count")
    check(len(CUBLAS_LINES) == 24, "bound-line count")
    check(PROPOSAL_LINE[2] == "proposal", "proposal marker")

    moduli131, product131, channels131, need131 = plan_product(131, False)
    check(product131 >= need131, "B=131 misses the redundant-bit need")
    check(product131 >= (1 << 132), "B=131 does not cover a signed 131-bit dot")
    _mod180, prod180, chan180, need180 = plan_product(180, False)
    check(len(_mod180) == 25 and chan180 == 25, "real 180-bit channel count")
    check(prod180 >= need180, "real 180-bit need")
    complex180 = choose_moduli(180, True)
    split_count = sum(1 for _p, kind in complex180 if kind == 1)
    inert_count = sum(1 for _p, kind in complex180 if kind == 2)
    complex_channels = sum(kind + 1 for _p, kind in complex180)
    check(split_count == 20 and inert_count == 6 and complex_channels == 58,
          "complex 180-bit channel count")

    worst_j = max(row[3] for row in CUBLAS_LINES)
    signed_need = 2 * worst_j * ((1 << 53) - 1) ** 2 + 1
    check(product131 > signed_need, "B=131 does not cover the heaviest bound line")
    for _stage, _site, _kind, length in CUBLAS_LINES:
        row_need = 2 * length * ((1 << 53) - 1) ** 2 + 1
        check(product131 > row_need, "a bound line exceeds the B=131 plan")

    demo = theorem_c([1000, -30, 5000, 7, -256], 256)
    check(demo["lo"] <= demo["total"] <= demo["hi"], "Theorem C misses the sum")
    check(demo["radius"] == 5 * 255, "Theorem C radius")
    check(abs(demo["dropped"]) <= demo["radius"], "dropped-bit radius")

    accepted, _mod = deletion_dot([100, -4, 20], [3, 5, -6], 131)
    check(accepted == 100 * 3 + (-4) * 5 + 20 * (-6), "aligned deletion dot")
    refused = False
    try:
        deletion_dot([1 << 80, 1 << 80], [1 << 80, 1 << 80], 131)
    except ValueError:
        refused = True
    check(refused, "Cauchy gate did not refuse the saturated row")
    try:
        deletion_dot([1, 1], [1, 1], 130)
        raise SystemExit("B=130 was accepted")
    except ValueError:
        pass
    wrap_moduli = [p for p, _k in choose_moduli(122, False)]
    wrapped, _modulus = crt_dot([(1 << 800) + 1], [1], wrap_moduli)
    check(wrapped != (1 << 800) + 1, "unaligned 2^800+1 was reconstructed by a 122-bit plan")

    kulisch = kulisch_report()
    floor = stage13_floor()
    check(floor["bits"] == 87, "stage-13 product bit length")
    check(floor["n_bits"] == 18 and floor["scale_bits"] == 70, "separate ceilings")
    check(18 + 70 == 88, "18+70")
    modulus62 = (1 << 62) - 1
    modulus84 = (1 << 84) - 1
    check(balanced(floor["value"], modulus62) != floor["value"], "rns62 reconstructed the stage-13 integer")
    check(balanced(floor["value"], modulus84) != floor["value"], "rns84 reconstructed the stage-13 integer")
    check(floor["value"] >= (1 << 86), "stage-13 integer below 2^86")
    check(modulus62 < (1 << 62) and modulus84 < (1 << 84), "channel width tags")

    one_slice = STAGE_N * ((1 << BETA) - 1) ** 2
    check(one_slice == 2622329577952322, "saturated slice dot")
    check(one_slice < (1 << 52), "slice dot is not below 2^52")
    check(one_slice < (1 << 53), "slice dot is not below 2^53")
    paired = STAGE_N * ((1 << (BETA + 1)) - 2) ** 2
    check(paired == (1 << 53) + 1482119057068296, "paired overflow excess")
    check(paired > (1 << 53), "paired schedule does not overflow")
    limit53 = (1 << 53) - 1
    paired_term = ((1 << (BETA + 1)) - 2) ** 2
    check(limit53 // paired_term == 131074, "largest paired n")
    check(SLICES * (SLICES + 1) // 2 == 21, "symmetric call count")
    check(SLICES * SLICES == 36, "general call count")
    slices16 = math.ceil(102 / 16)
    check(slices16 == 7, "beta 16 slice count")
    check(slices16 * (slices16 + 1) // 2 == 28, "beta 16 concat launches")
    # Every subset of signed one-slice products is bounded by the positive saturation.
    check(one_slice < (1 << 52), "classical partial sums stay inside 2^52")

    demo_rows = []
    for i in range(3):
        row = []
        for j in range(4):
            row.append((i + 1) * (1 << 85) + (j - 1) * (1 << 40) + (i * j - 3))
        demo_rows.append(row)
    gram, calls = symmetric_ozaki(demo_rows)
    gram_f, calls_f = symmetric_ozaki(demo_rows, use_float=True)
    check(calls == 21 and calls_f == 21, "demo symmetric calls")
    check(gram == exact_gram(demo_rows), "symmetric gram")
    check(gram_f == gram, "float slice gems or the symmetrizer drifted")
    wide_entry = (1 << 85) + 3
    check(float(wide_entry) != wide_entry, "an 85-bit integer survived binary64")

    left = [[(i + 3) * (1 << 50) - j * 17] for i in range(2) for j in range(1)]
    # left is 2 x 1; build a genuine 2 x 3 times 3 x 2 product.
    left = []
    right = []
    for i in range(2):
        left.append([(i + 1) * (1 << 60) + (j - 1) * (1 << 20) - 5 for j in range(3)])
    for i in range(3):
        right.append([(2 - i) * (1 << 40) + j * 9 - 4 for j in range(2)])
    general, general_calls = general_ozaki(left, right)
    concat, concat_calls, concat_wide = general_concat(left, right)
    check(general_calls == 36, "general schedule call count")
    check(concat_calls == 21 and concat_wide == 15, "concat schedule shape")
    check(general == exact_product(left, right), "general Ozaki product")
    check(concat == general, "concat Ozaki product")

    corner = 128 * 128
    check(TILE_STEP == 130944, "tile step")
    check(TILE_STEP * corner == 2145386496, "tile-step corner product")
    check(INT32_MAX - TILE_STEP * corner == 2097151, "tile-step slack")
    check(K_BLOCK_MAX * corner == 2147221504, "block-max corner product")
    check(INT32_MAX - K_BLOCK_MAX * corner == 262143, "block-max slack")
    check((1 << 17) * corner == (1 << 31), "131072 overflows signed int32")
    check(127 * 127 * K_BLOCK_MAX < INT32_MAX, "interior corner")
    schedule = amx_tdpbssd_schedule(432000)
    check(len(schedule) == 4, "heaviest row tile count")
    check(sum(raw for _off, raw, _pad in schedule) == 432000, "tile cover")
    xs = [(-128 if index % 2 == 0 else 127) for index in range(200)]
    ys = [(127 if index % 3 else -128) for index in range(200)]
    tiled, tiles = dot_int8_tiled(xs, ys, step=64)
    check(tiles > 1, "demo used one tile")
    check(tiled == sum(a * b for a, b in zip(xs, ys)), "tiled int8 dot")

    panels = inertia_panels(1, 10**21)
    check(panels["exact8"] == -2 and panels["fp8"] == 1.0, "eight-term panel")
    check(panels["exact6"] == 2 and panels["fp6"] == -1.0, "six-term panel")
    check(panels["oz8"] == -2 and panels["oz6"] == 2, "Ozaki panel repair")
    check(panels["certified_flips"] == 0, "certified sign flips")
    check(panels["fp64_flips"] == 2, "binary64 sign flips")
    check(panels["certified_signs"] == [-1, 1], "certified shifted signs")
    check(panels["floating_signs"] == [1, -1], "binary64 shifted signs")
    # Residue reconstruction of the same panels.
    mod64 = [p for p, _k in choose_moduli(64, False)]
    rec8, _p = rns_dot(
        [1 << 27, 1 << 27, 1, 1, 1, 1 << 27, 1 << 27, 1],
        [1 << 27, 1 << 27, -1, -1, -1, -(1 << 27), -(1 << 27), 1],
        mod64,
    )
    check(rec8 == -2, "residue eight-term panel")

    samples_e = (0.0, 1.0, -1.0, 0.5, -0.5, 2.0, -2.0, 10.0, -10.0, 20.0, 100.0, 700.0, 746.0, -746.0)
    for sample in samples_e:
        k, m_hi, m_lo, err_bound = theorem_e(sample)
        check(err_bound <= math.ldexp(1.0, -96), "theoremE sample bound")
        if sample == 0.0:
            check(k == 0 and m_hi == 0.0 and m_lo == 0.0 and err_bound == 0.0, "exp(0)")
            continue
        ok, o_lo, o_hi = oracle_exp_scaled(sample)
        check(ok == k, "exp oracle degree index")
        dd_num, dd_den = dd_rational(1.0, 0.0)
        # 1 + m_hi + m_lo as an exact rational.
        one_n, one_d = float_to_ratio(1.0)
        m_num, m_den = dd_rational(m_hi, m_lo)
        sum_num = one_n * m_den + m_num * one_d
        sum_den = one_d * m_den
        # The oracle encloses exp(r) = exp(x) 2^{-k}.
        centre = Fraction(sum_num, sum_den)
        err_fr = Fraction(0) if err_bound == 0.0 else Fraction(*float_to_ratio(err_bound))
        check(o_lo - err_fr <= centre <= o_hi + err_fr, "theoremE misses the oracle")
        if abs(sample) <= 10.0:
            lib = float_to_ratio(math.exp(sample))
            # 2^k * (1+m) versus libm, loose absolute tolerance 2^{-40}.
            scaled_num = sum_num << k if k >= 0 else sum_num
            scaled_den = sum_den << (-k) if k < 0 else sum_den
            gap = ratio_err_pow2(scaled_num, scaled_den, lib[0], lib[1])
            lib_exp = floor_log2_ratio(abs(lib[0]), lib[1])
            # Four binary64 ulps. The rational value is tighter than libm rounding.
            check(gap <= math.ldexp(1.0, lib_exp - 50), "theoremE disagrees with libm on a small argument")

    samples_sc = (0.0, 2.0**-10, 0.5, 1.0, 1.5, 2.0, -2.0, 3.0, 10.0, 100.0, 2.0**10, -(2.0**10), 2.0**20, -(2.0**20))
    for sample in samples_sc:
        s_hi, s_lo, s_err, c_hi, c_lo, c_err, s_enc, c_enc = theorem_sc(sample)
        check(s_err <= math.ldexp(1.0, -96), "theoremSC sine absolute bound")
        check(c_err <= math.ldexp(1.0, -96), "theoremSC cosine absolute bound")
        s_rel = relative_ok(s_err, s_enc[0], s_enc[1])
        c_rel = relative_ok(c_err, c_enc[0], c_enc[1])
        if s_rel is not None:
            check(s_rel, "theoremSC sine relative bound")
        if c_rel is not None:
            check(c_rel, "theoremSC cosine relative bound")
        if abs(sample) <= 2.0:
            s_gap = ratio_err_pow2(*dd_rational(s_hi, s_lo), *float_to_ratio(math.sin(sample)))
            c_gap = ratio_err_pow2(*dd_rational(c_hi, c_lo), *float_to_ratio(math.cos(sample)))
            check(s_gap <= math.ldexp(1.0, -40), "sine disagrees with libm")
            check(c_gap <= math.ldexp(1.0, -40), "cosine disagrees with libm")

    open_fallback = 0
    payne_points = (2.0**20, 2.0**25, 2.0**100, 2.0**500, 2.0**1000, -(2.0**25), -(2.0**100), -(2.0**500))
    zimmermann = float.fromhex("0x1.25133ca3904dfp+20")
    payne_points = payne_points + (zimmermann, -zimmermann)
    for sample in payne_points:
        quadrant, r_hi, r_lo, err_bound = payne_hanek_tuple(sample)[0]
        check(0 <= quadrant <= 3, "quadrant range")
        _pair, detail = payne_hanek_tuple(sample)
        check(detail["rho_lo"] >= -detail["quarter_hi"], "rho lower")
        check(detail["rho_hi"] <= detail["quarter_hi"], "rho upper")
        check(err_bound <= math.ldexp(1.0, -80), "reduction error")
        s_hi, s_lo, s_err = o_sin(sample)
        c_hi, c_lo, c_err = o_cos(sample)
        if s_hi is None or c_hi is None:
            open_fallback += 1
        oracle_detail, o_sin_pair, o_cos_pair = oracle_sin_cos(sample)
        s_lo_q, s_hi_q = apply_quadrant(oracle_detail["q"], o_sin_pair, o_cos_pair, "sin")
        c_lo_q, c_hi_q = apply_quadrant(oracle_detail["q"], o_sin_pair, o_cos_pair, "cos")
        s_num, s_den = dd_rational(s_hi, s_lo)
        c_num, c_den = dd_rational(c_hi, c_lo)
        s_centre = Fraction(s_num, s_den)
        c_centre = Fraction(c_num, c_den)
        s_allow = Fraction(0) if s_err == 0.0 else Fraction(*float_to_ratio(s_err))
        c_allow = Fraction(0) if c_err == 0.0 else Fraction(*float_to_ratio(c_err))
        check(s_lo_q - s_allow <= s_centre <= s_hi_q + s_allow, "o_sin misses the oracle")
        check(c_lo_q - c_allow <= c_centre <= c_hi_q + c_allow, "o_cos misses the oracle")
        check(oracle_detail["quadrant"] == quadrant, "quadrant disagrees with the independent reduction")
    check(open_fallback == 0, "open fallback")

    quotients = (
        (1.0, 0.0, 1.0, 0.0),
        (1.0, 1.0, 1.0, 1.0),
        (1.0, -1.0, 1.0, 1.0),
        (3.0, 4.0, 1.0, -2.0),
        (1.0, 2.0**-60, 1.0, 0.0),
        (2.0**120, -(2.0**80), 2.0**40, 2.0**20),
        (2.0**-80, 2.0**-90, -(2.0**-20), 2.0**-30),
        (1.0 + 2.0**-40, 1.0 - 2.0**-40, 1.0 + 2.0**-52, 1.0 - 2.0**-52),
        (0.0, 0.0, 1.0, 1.0),
        (-5.0, 7.0, 2.0**-10, -(2.0**8)),
    )
    max_milli_ulp = 0
    for a, b, c, d in quotients:
        got = complex_quotient(a, b, c, d)
        for err, ulp_exp in ((got["re_err"], got["re_ulp_exp"]), (got["im_err"], got["im_ulp_exp"])):
            if err == 0.0:
                continue
            # err / ulp = err / 2^{ulp_exp}. Record thousandths, rounded upward.
            err_n, err_d = float_to_ratio(err)
            if ulp_exp >= 0:
                # err / 2^{ulp_exp} = err_n / (err_d * 2^{ulp_exp})
                den = err_d << ulp_exp
                milli = ceil_div(err_n * 1000, den)
            else:
                milli = ceil_div(err_n * 1000 * (1 << (-ulp_exp)), err_d)
            if milli > max_milli_ulp:
                max_milli_ulp = milli
            check(milli <= 2000, "complex quotient reached 2 ulp")
    check(max_milli_ulp < 2100, "complex quotient does not beat the 2.1 ulp allowance")

    companion = julia_sha256()
    check(len(companion) == 64, "companion hash")

    lines = [
        "cublas_bound_lines 24",
        "cublas_proposal_lines 1",
        "cublas_bounds_second_model 6",
        "cublas_cell_models_bound 9",
        "cublas_holds 9",
        "choose_moduli_131_count %d" % len(moduli131),
        "choose_moduli_131_channels %d" % channels131,
        "choose_moduli_131_product_bits %d" % (product131.bit_length() - 1),
        "choose_moduli_131_meets_need 1",
        "choose_moduli_180_count 25",
        "choose_moduli_180_channels 25",
        "choose_moduli_180_complex_channels 58",
        "theorem_c_contains_truth 1",
        "theorem_c_radius_is_j_times_g_minus_1 1",
        "cauchy_gate_accepts 1",
        "cauchy_gate_rejects 1",
        "unaligned_131_window_collision 1",
        "kulisch_signed_modulus_bits 4221",
        "kulisch_sum_below_2_4220 1",
        "kulisch_window_shift %d" % kulisch["shift"],
        "stage13_product_bits 87",
        "stage13_separate_ceilings 88",
        "rns62_reconstructs_stage13 0",
        "rns84_reconstructs_stage13 0",
        "ozaki_beta 17",
        "ozaki_slices 6",
        "ozaki_n 152642",
        "ozaki_symmetric_dgemms 21",
        "ozaki_general_dgemms 36",
        "ozaki_general_concat_launches 21",
        "ozaki_general_beta16_launches 28",
        "ozaki_max_slice_dot 2622329577952322",
        "ozaki_max_slice_dot_below_2_52 1",
        "ozaki_paired_product %d" % paired,
        "ozaki_paired_overflows_2_53 1",
        "ozaki_paired_n_max 131074",
        "ozaki_gram_exact 1",
        "ozaki_float_partials_exact 1",
        "ozaki_symmetrizer_matches 1",
        "amx_instruction tdpbssd",
        "amx_k_block_max 131056",
        "amx_tile_step 130944",
        "amx_tile_product 2145386496",
        "amx_int32_max 2147483647",
        "amx_tile_slack 2097151",
        "amx_k_block_product 2147221504",
        "amx_k_131072_overflows 1",
        "amx_heaviest_row_tiles 4",
        "inertia_exact_8 -2",
        "inertia_fp64_8 1",
        "inertia_exact_6 2",
        "inertia_fp64_6 -1",
        "inertia_certified_sign_flips 0",
        "inertia_fp64_sign_flips 2",
        "delta_num 1",
        "delta_den 1000000000000000000000",
        "theorem_e_samples %d" % len(samples_e),
        "theorem_e_max_err_le_2_m96 1",
        "theorem_sc_samples %d" % len(samples_sc),
        "theorem_sc_rel_le_2_m68 1",
        "payne_samples %d" % len(payne_points),
        "payne_quadrant_matches 1",
        "payne_reduced_inside_quarter_pi 1",
        "payne_sin_matches_oracle 1",
        "open_fallback_count 0",
        "complex_quot_samples %d" % len(quotients),
        "complex_quot_max_milli_ulp %d" % max_milli_ulp,
        "complex_quot_under_2_ulp 1",
        "complex_quot_beats_2_1_allowance 1",
        "julia_sha256 %s" % companion,
        "ALL_STAGE13_U2_CHECKS_PASS",
    ]
    print("\n".join(lines))


if __name__ == "__main__":
    main()
