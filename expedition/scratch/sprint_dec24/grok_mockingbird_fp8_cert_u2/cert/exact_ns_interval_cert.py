#!/usr/bin/env python3
"""Exact rational-interval certificate for the Mockingbird NS schedules.

CERT6_ROBUST, CERT7_ROBUST and CERT8_ROBUST are certified with
``fractions.Fraction`` and ``int`` only. Published decimal literals are
rounded to binary64 by integer round-ties-to-even; every later bound is an
outward dyadic enclosure. No ``float`` is used.

The scalar step is the odd quintic ``p(s) = a s + b s^3 + c s^5``.
The reachable image of a closed interval under a composition of quintics is
the composition of the exact images. Critical points solve
``5 c u^2 + 3 b u + a = 0`` in ``u = s^2`` and are enclosed by rational
square-root bounds.

Rounding model (worst case, stated and proved, not the unpublished measured
model behind the empirical safety factors 4.29 / 3.57):

  plain E4M3 on [1/2, 1]:     ε_q = 2^{-5}  = 1/32
  2-slice X = X̂ + 2^{-6} R̂:  ε_q = 2^{-10} = 1/1024
  BF16 half-ulp on [1/2, 1]:  2^{-9} = 1/512
  sharp split error is 1/1024 = 39/40000 + 1/640000,
  so the decimal 9.75e-4 is strictly below the sharp bound.

  fp32 GEMM accumulation of inner length m (Higham):
      1 + γ(m) = 2^{24} / (2^{24} - m)
      ε_t = ε_q(format_t) * (1 + γ(m))

  split_flags: residual_steps = k keeps the 2-slice format on the first k
  steps (0-based indices < k) and plain E4M3 after that. CERT6's kernel
  preset is k = 3; CERT7 and CERT8 preset k = all steps.

Safety factor s(k, m) is the largest multiplier of that ε_t for which the
reachable set still meets the contract. Two contracts are certified:

  BAND   final image of [1/250, 80/81] lies in [1 - 102/100000, 1 + 102/100000]
  SCALE  every intermediate peak on [0, 80/81] stays ≤ (21/20) M_k

The class requirement quoted from the schedules is s ≥ 33/10.
"""

from __future__ import annotations

import hashlib
from fractions import Fraction

# Output endpoints live on this dyadic grid. Enclosure slack below one ulp
# is covered by the outward snap plus one guard ulp.
PREC = 80
SQRT_PREC = 120

# Exact constants of the robust normalization. 1.0125 = 81/80.
MARGIN = Fraction(81, 80)
U_MAX = Fraction(80, 81)          # 1/MARGIN
DOMAIN_HI = Fraction(81, 80)      # the polynomial domain [0, 1.0125]
BAND_LO = Fraction(1, 250)        # 0.004
LIFT_LEVEL = Fraction(99, 100)    # 0.99
BAND_CAP = Fraction(102, 100000)  # 1.02e-3, also the overshoot cap above 1
SCALE_MARGIN = Fraction(21, 20)   # 1.05 body-rounding margin
SAFETY_MIN = Fraction(33, 10)     # s ≥ 3.3
FP32_U = Fraction(1, 1 << 24)
M_GEMM = (512, 2048, 7168)

EPS_PLAIN = Fraction(1, 32)       # 2^{-5}
EPS_SPLIT = Fraction(1, 1024)     # 2^{-10}
EPS_BF16 = Fraction(1, 512)       # 2^{-9}
EPS_DECIMAL_975 = Fraction(39, 40000)  # 9.75e-4

A2 = (Fraction(15, 8), Fraction(-10, 8), Fraction(3, 8))

# Decimal literals copied from mb_schedules.py. Binary64 values are derived.
_CERT6_DEC = (
    ("7.713836073304445", "-18.109203234304683", "11.759928808987265"),
    ("4.029349049448734", "-2.4637524419210606", "0.3865342951444445"),
    ("3.556790587371959", "-2.160580051276173", "0.33647189659207244"),
    ("3.173214415783281", "-2.2765431684502397", "0.44970147658080745"),
    ("2.2844073865321888", "-1.6275101526617093", "0.40523811687249006"),
    ("1.8684713274709053", "-1.224920369917123", "0.35674055037137486"),
)
_CERT7_DEC = (
    ("7.986680462622052", "-20.251095346319797", "14.676220699028363"),
    ("3.344618014864079", "-1.540511686103452", "0.18220221483900878"),
    ("3.8629511851403593", "-2.603742446933497", "0.45518263648502527"),
    ("3.849983457100523", "-2.672825294193377", "0.5005569221457886"),
    ("2.525248473758981", "-1.5526898063293293", "0.28521648487179274"),
    ("2.068376659326642", "-1.4534949843582121", "0.4146836884265273"),
    ("1.8292270759381286", "-1.1601877686883373", "0.3309486939107844"),
)
_CERT8_DEC = (
    ("7.651539922531815", "-18.74959251228371", "13.054330115853132"),
    ("3.6581813799544323", "-2.0702141946091386", "0.3316085810326972"),
    ("3.6168065915961036", "-2.060309375630617", "0.3009021299982196"),
    ("3.5733786025329626", "-2.300604480426502", "0.4111326310600629"),
    ("3.0113795881931074", "-2.1475231796611145", "0.43298736210537714"),
    ("2.1508875763873387", "-1.5309467406168784", "0.4040281852252117"),
    ("1.8800772399162213", "-1.2555972729334468", "0.3755311547092021"),
    ("1.875000046864436", "-1.2500000521582957", "0.3750000052938605"),
)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def floor_log2(x: Fraction) -> int:
    """Largest integer e with 2^e ≤ x. x must be positive."""
    check(x > 0, "floor_log2 of a non-positive")
    n, d = x.numerator, x.denominator
    e = n.bit_length() - d.bit_length()
    two = Fraction(1 << e) if e >= 0 else Fraction(1, 1 << -e)
    if two > x:
        e -= 1
        two /= 2
    elif two * 2 <= x:
        e += 1
    return e


def round_binary64(x: Fraction) -> Fraction:
    """Round a rational to the nearest binary64 value, ties to even.

    Coefficients of the schedules are normal, so subnormals and overflow
    are rejected.
    """
    if x == 0:
        return Fraction(0)
    sign = 1 if x > 0 else -1
    x = abs(x)
    e = floor_log2(x)
    check(-1022 <= e <= 1023, "binary64 exponent out of the normal range")
    # Scaled significand in units of 2^{e-52}, integer nearest has 53 bits.
    shift = 52 - e
    scaled = x * (1 << shift) if shift >= 0 else x / (1 << -shift)
    n, d = scaled.numerator, scaled.denominator
    q, r = divmod(n, d)
    twice = 2 * r
    if twice < d or (twice == d and q % 2 == 0):
        mant = q
    else:
        mant = q + 1
    check(mant >= (1 << 52), "mantissa fell below the normal range")
    if mant == (1 << 53):
        mant = 1 << 52
        e += 1
        check(e <= 1023, "binary64 overflow on tie")
    unit_shift = e - 52
    mag = Fraction(mant, 1) * (Fraction(1 << unit_shift) if unit_shift >= 0 else Fraction(1, 1 << -unit_shift))
    return sign * mag


def _schedule(rows: tuple[tuple[str, str, str], ...]) -> tuple[tuple[Fraction, Fraction, Fraction], ...]:
    out = []
    for a, b, c in rows:
        out.append((round_binary64(Fraction(a)), round_binary64(Fraction(b)), round_binary64(Fraction(c))))
    return tuple(out)


CERT6_ROBUST = _schedule(_CERT6_DEC)
CERT7_ROBUST = _schedule(_CERT7_DEC)
CERT8_ROBUST = _schedule(_CERT8_DEC)
SCHEDULES = (
    ("CERT6_ROBUST", CERT6_ROBUST, 3),
    ("CERT7_ROBUST", CERT7_ROBUST, 7),
    ("CERT8_ROBUST", CERT8_ROBUST, 8),
)


def snap_down(x: Fraction, prec: int = PREC) -> Fraction:
    scale = 1 << prec
    q = (x.numerator * scale) // x.denominator
    return Fraction(q, scale)


def snap_up(x: Fraction, prec: int = PREC) -> Fraction:
    return -snap_down(-x, prec)


def snap_out(lo: Fraction, hi: Fraction, prec: int = PREC) -> tuple[Fraction, Fraction]:
    return snap_down(lo, prec), snap_up(hi, prec)


def isqrt(n: int) -> int:
    check(n >= 0, "isqrt of a negative")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def sqrt_enc(x: Fraction, prec: int = SQRT_PREC) -> tuple[Fraction, Fraction]:
    """Dyadic enclosure lo^2 ≤ x ≤ hi^2, hi - lo ≤ 2^{-prec}, for x ≥ 0."""
    if x == 0:
        return Fraction(0), Fraction(0)
    check(x > 0, "sqrt of a negative")
    n, d = x.numerator, x.denominator
    shift = 2 * prec
    q = (n << shift) // d
    r = (n << shift) % d
    s = isqrt(q)
    lo = Fraction(s, 1 << prec)
    if r == 0 and s * s == q:
        check(lo * lo == x, "exact sqrt enclosure failed")
        return lo, lo
    hi = Fraction(s + 1, 1 << prec)
    check(lo * lo <= x <= hi * hi, "sqrt enclosure does not contain the radicand")
    return lo, hi


def horner(a: Fraction, b: Fraction, c: Fraction, s: Fraction) -> Fraction:
    s2 = s * s
    return s * (a + s2 * (b + c * s2))


def deriv(a: Fraction, b: Fraction, c: Fraction, s: Fraction) -> Fraction:
    s2 = s * s
    return a + 3 * b * s2 + 5 * c * s2 * s2


def second(b: Fraction, c: Fraction, s: Fraction) -> Fraction:
    return 6 * b * s + 20 * c * s * s * s


def third_abs_bound(b: Fraction, c: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    """Upper bound of |p'''| = |6 b + 60 c s^2| on [lo, hi]."""
    def at(s: Fraction) -> Fraction:
        return abs(6 * b + 60 * c * s * s)
    return max(at(lo), at(hi))


def second_abs_bound(b: Fraction, c: Fraction, lo: Fraction, hi: Fraction) -> Fraction:
    """Upper bound of |p''| on [lo, hi]."""
    bound = max(abs(second(b, c, lo)), abs(second(b, c, hi)))
    if c != 0:
        uu = -b / (10 * c)
        if uu > 0:
            rlo, rhi = sqrt_enc(uu, 40)
            if rhi >= lo and rlo <= hi:
                mid_lo = rlo if rlo > lo else lo
                mid_hi = rhi if rhi < hi else hi
                bound = max(bound, abs(second(b, c, mid_lo)), abs(second(b, c, mid_hi)))
    width = hi - lo
    if width > 0:
        bound += third_abs_bound(b, c, lo, hi) * width
    return bound


class Crit:
    """One positive critical point of a quintic, s = sqrt(u) > 0."""

    def __init__(self, s_lo: Fraction, s_hi: Fraction, kind: str, p_lo: Fraction, p_hi: Fraction) -> None:
        self.s_lo = s_lo
        self.s_hi = s_hi
        self.kind = kind
        self.p_lo = p_lo
        self.p_hi = p_hi


def critical_points(a: Fraction, b: Fraction, c: Fraction) -> tuple[Fraction, tuple[Crit, ...]]:
    """Enclose every positive root of p'. Return (discriminant, witnesses)."""
    aa = 5 * c
    bb = 3 * b
    disc = bb * bb - 4 * aa * a
    if disc < 0 or aa == 0:
        if aa == 0 and bb != 0:
            u = -a / bb
            roots = [(u, u)] if u > 0 else []
        else:
            return disc, ()
    elif disc == 0:
        u = -bb / (2 * aa)
        roots = [(u, u)] if u > 0 else []
    else:
        slo, shi = sqrt_enc(disc, SQRT_PREC)
        roots = []
        for sign in (1, -1):
            if sign > 0:
                nlo, nhi = -bb + slo, -bb + shi
            else:
                nlo, nhi = -bb - shi, -bb - slo
            den = 2 * aa
            if den > 0:
                ulo, uhi = nlo / den, nhi / den
            else:
                ulo, uhi = nhi / den, nlo / den
            if uhi <= 0:
                continue
            if ulo < 0:
                ulo = Fraction(0)
            roots.append((ulo, uhi))
    found: list[Crit] = []
    for ulo, uhi in roots:
        if uhi == 0:
            continue
        clo = sqrt_enc(ulo, SQRT_PREC)[0] if ulo > 0 else Fraction(0)
        chi = sqrt_enc(uhi, SQRT_PREC)[1]
        # p on the tiny enclosure: values lie within |p''|*W^2 of an endpoint.
        width = chi - clo
        p2 = second_abs_bound(b, c, clo, chi)
        slack = p2 * width * width
        y_lo = min(horner(a, b, c, clo), horner(a, b, c, chi)) - slack
        y_hi = max(horner(a, b, c, clo), horner(a, b, c, chi)) + slack
        y_lo, y_hi = snap_out(y_lo, y_hi, PREC)
        # One extra ulp covers slack that snapped away.
        ulp = Fraction(1, 1 << PREC)
        y_lo -= ulp
        y_hi += ulp
        mid = (clo + chi) / 2
        curv = second(b, c, mid)
        if curv < 0:
            kind = "local-max"
        elif curv > 0:
            kind = "local-min"
        else:
            kind = "flat"
        # Derivative at the enclosure must be consistent with a root of p'.
        d_lo = min(deriv(a, b, c, clo), deriv(a, b, c, chi))
        d_hi = max(deriv(a, b, c, clo), deriv(a, b, c, chi))
        lip = p2 * width
        check(d_lo - lip <= 0 <= d_hi + lip, "critical enclosure missed p' = 0")
        found.append(Crit(snap_down(clo, PREC), snap_up(chi, PREC), kind, y_lo, y_hi))
    found.sort(key=lambda z: z.s_lo)
    return disc, tuple(found)


def range_p(
    a: Fraction,
    b: Fraction,
    c: Fraction,
    lo: Fraction,
    hi: Fraction,
    crits: tuple[Crit, ...],
) -> tuple[Fraction, Fraction]:
    """Outward enclosure of p([lo, hi])."""
    check(lo <= hi, "empty interval")
    lo = snap_down(lo)
    hi = snap_up(hi)
    ys_lo = [horner(a, b, c, lo), horner(a, b, c, hi)]
    ys_hi = list(ys_lo)
    if lo < 0 < hi:
        ys_lo.append(Fraction(0))
        ys_hi.append(Fraction(0))
    for cr in crits:
        for sign in (1, -1):
            clo, chi = sign * cr.s_lo, sign * cr.s_hi
            if clo > chi:
                clo, chi = chi, clo
            if chi <= lo or clo >= hi:
                continue
            # Critical value enclosure is already outward. Intersecting a
            # boundary only shrinks the attainable set, so the enclosure
            # remains valid (and may be one ulp pessimistic).
            ys_lo.append(cr.p_lo if sign > 0 else -cr.p_hi)
            ys_hi.append(cr.p_hi if sign > 0 else -cr.p_lo)
    return snap_out(min(ys_lo), max(ys_hi))


def compose(
    steps: tuple[tuple[Fraction, Fraction, Fraction], ...],
    crit_table: tuple[tuple[Crit, ...], ...],
    lo: Fraction,
    hi: Fraction,
    eps: tuple[Fraction, ...] | None = None,
) -> tuple[tuple[Fraction, Fraction], ...]:
    """Reachable image after each step. eps[t] widens step t by ±eps[t]."""
    img = (lo, hi)
    out = []
    for t, ((a, b, c), crits) in enumerate(zip(steps, crit_table)):
        img = range_p(a, b, c, img[0], img[1], crits)
        if eps is not None and eps[t] != 0:
            e = eps[t]
            img = snap_out(img[0] - e, img[1] + e)
        out.append(img)
    return tuple(out)


def eval_steps_enc(
    steps: tuple[tuple[Fraction, Fraction, Fraction], ...],
    s: Fraction,
    prec: int = PREC,
) -> tuple[Fraction, Fraction]:
    """Outward enclosure of the exact composition at one rational point.

    Each step expands about a dyadic center and bounds the remainder by a
    Lipschitz constant of p'. The integers stay O(prec) bits.
    """
    lo, hi = snap_out(s, s, prec)
    for a, b, c in steps:
        center = lo
        radius = hi - lo
        pc = horner(a, b, c, center)
        magnitude = max(abs(lo), abs(hi), Fraction(1))
        lip = abs(a) + 3 * abs(b) * magnitude ** 2 + 5 * abs(c) * magnitude ** 4
        # |p''| ≤ 6|b| M + 20|c| M^3, so the Lipschitz constant of p' on the
        # radius is absorbed by evaluating the crude bound at magnitude.
        rad = lip * radius
        lo, hi = snap_out(pc - rad, pc + rad, prec)
    return lo, hi


def band_error(lo: Fraction, hi: Fraction) -> Fraction:
    return max(abs(lo - 1), abs(hi - 1))


def gamma_factor(m: int) -> Fraction:
    """1 + γ_m(fp32) = 2^{24} / (2^{24} - m)."""
    check(0 < m < (1 << 24), "m outside the fp32 Higham range")
    return Fraction(1 << 24, (1 << 24) - m)


def eps_schedule(n: int, k_split: int, m: int, scale: Fraction) -> tuple[Fraction, ...]:
    """Per-step absolute error. First k_split steps use the 2-slice bound."""
    inflate = gamma_factor(m)
    out = []
    for t in range(n):
        eq = EPS_SPLIT if t < k_split else EPS_PLAIN
        out.append(scale * eq * inflate)
    return tuple(out)


def meets(images: tuple[tuple[Fraction, Fraction], ...], contract: str, peaks: tuple[Fraction, ...] | None) -> bool:
    final = images[-1]
    if contract == "BAND":
        return final[0] >= 1 - BAND_CAP and final[1] <= 1 + BAND_CAP
    if contract == "SCALE":
        check(peaks is not None, "SCALE needs exact peaks")
        for img, cap in zip(images, peaks):
            if max(abs(img[0]), abs(img[1])) > SCALE_MARGIN * cap:
                return False
        return True
    if contract == "BOTH":
        return meets(images, "BAND", peaks) and meets(images, "SCALE", peaks)
    raise AssertionError("unknown contract")


def max_safety(
    steps: tuple[tuple[Fraction, Fraction, Fraction], ...],
    crit_table: tuple[tuple[Crit, ...], ...],
    domain: tuple[Fraction, Fraction],
    k_split: int,
    m: int,
    contract: str,
    peaks: tuple[Fraction, ...] | None,
    bits: int = 16,
) -> tuple[Fraction, Fraction]:
    """Bracket the safety factor. lo is certified safe, hi is certified unsafe.

    The search tops out at 2^bits in the last unit, on the cap [0, 64].
    """
    cap = Fraction(64)
    # S = 0 must be checked by the caller for the exact map. A positive lo
    # is a certified multiplier.
    lo = Fraction(0)
    hi = cap
    if not _safe(steps, crit_table, domain, k_split, m, cap, contract, peaks):
        for _ in range(bits):
            mid = (lo + hi) / 2
            if _safe(steps, crit_table, domain, k_split, m, mid, contract, peaks):
                lo = mid
            else:
                hi = mid
    else:
        lo = cap
        hi = cap
    return lo, hi


def _safe(
    steps, crit_table, domain, k_split, m, scale: Fraction, contract: str, peaks
) -> bool:
    if scale == 0:
        eps = None
    else:
        eps = eps_schedule(len(steps), k_split, m, scale)
    images = compose(steps, crit_table, domain[0], domain[1], eps)
    return meets(images, contract, peaks)


def dec(x: Fraction, digits: int = 16) -> str:
    """Round-to-nearest decimal, ties away from zero. Exact integer arithmetic."""
    sign = "-" if x < 0 else ""
    x = abs(x)
    q, r = divmod(x.numerator, x.denominator)
    chars = [str(q), "."]
    for i in range(digits):
        r *= 10
        digit, r = divmod(r, x.denominator)
        chars.append(str(digit))
    # Round the tail.
    if 2 * r > x.denominator or (2 * r == x.denominator):
        # increment
        body = list(chars)
        idx = len(body) - 1
        while idx >= 0:
            if body[idx] == ".":
                idx -= 1
                continue
            if body[idx] != "9":
                body[idx] = str(int(body[idx]) + 1)
                break
            body[idx] = "0"
            idx -= 1
        else:
            body[0] = str(int(body[0]) + 1)
        chars = body
    text = "".join(chars).rstrip("0")
    if text.endswith("."):
        text += "0"
    return sign + text


def e4m3_codepoints() -> tuple[Fraction, ...]:
    """Nonnegative finite OCP E4M3FN codepoints, as exact dyadics.

    Subnormals: m · 2^{-9}, m = 0..7.
    Normals: (1 + m/8) · 2^{e-7} for stored exponent e = 1..14 (m = 0..7)
    and e = 15 (m = 0..6). The all-ones mantissa at e = 15 is NaN.
    """
    vals = [Fraction(m, 1 << 9) for m in range(8)]
    for exp in range(1, 16):
        last = 7 if exp < 15 else 6
        for mant in range(last + 1):
            # (8+mant) * 2^{exp-10}
            shift = exp - 10
            base = 8 + mant
            if shift >= 0:
                vals.append(Fraction(base << shift, 1))
            else:
                vals.append(Fraction(base, 1 << -shift))
    vals = sorted(set(vals))
    check(vals[0] == 0 and vals[-1] == 448, "E4M3 table endpoints")
    return tuple(vals)


def max_rn_error(codes: tuple[Fraction, ...], lo: Fraction, hi: Fraction) -> Fraction:
    """Max round-to-nearest error of a codepoint set on [lo, hi].

    Equal to half the widest consecutive gap whose Voronoi cell meets the
    interval. Gaps are between the greatest codepoint ≤ lo and the least
    codepoint ≥ hi, extended by one neighbour on each side so a midpoint
    just inside the interval is seen.
    """
    check(lo < hi, "empty error interval")
    inside = [v for v in codes if lo <= v <= hi]
    check(inside, "no codepoint inside the interval")
    left = max(v for v in codes if v <= inside[0])
    right_candidates = [v for v in codes if v >= inside[-1]]
    right = min(right_candidates)
    # Neighbours beyond the covering codepoints, if any, set the outer gaps.
    lower = [v for v in codes if v < left]
    upper = [v for v in codes if v > right]
    window = []
    if lower:
        window.append(max(lower))
    window.extend(v for v in codes if left <= v <= right)
    if upper:
        window.append(min(upper))
    worst = Fraction(0)
    for u, v in zip(window, window[1:]):
        gap = v - u
        mid = (u + v) / 2
        # The Voronoi cell (u, v) contributes if it meets [lo, hi].
        if v <= lo or u >= hi:
            continue
        half = gap / 2
        if half > worst:
            worst = half
        # Midpoint error is exactly half, and at least one midpoint-adjacent
        # point of the cell lies in the closed interval when the cell meets it.
        check(abs(mid - u) == half and abs(mid - v) == half, "midpoint")
    return worst


def prove_quantizers(codes: tuple[Fraction, ...]) -> None:
    plain = max_rn_error(codes, Fraction(1, 2), Fraction(1))
    check(plain == EPS_PLAIN, f"plain E4M3 error {plain} != 1/32")
    # Residual lives in [-2, 2]. The positive side has the coarse binade.
    resid = max_rn_error(codes, Fraction(0), Fraction(2))
    check(resid == Fraction(1, 16), f"E4M3 error on [0, 2] is {resid}, expected 1/16")
    split = resid / 64
    check(split == EPS_SPLIT, f"2-slice error {split} != 1/1024")
    check(EPS_SPLIT < EPS_BF16, "split must beat BF16 half-ulp 2^{-9}")
    gap = EPS_SPLIT - EPS_DECIMAL_975
    check(gap == Fraction(1, 640000), "9.75e-4 must sit 1/640000 under 2^{-10}")
    check(EPS_DECIMAL_975 < EPS_SPLIT < EPS_BF16, "decimal / sharp / BF16 order")


def prove_a2() -> None:
    a, b, c = A2
    check(horner(a, b, c, Fraction(1)) == 1, "A2 f(1)")
    check(deriv(a, b, c, Fraction(1)) == 0, "A2 f'(1)")
    check(second(b, c, Fraction(1)) == 0, "A2 f''(1)")
    # 1 - f(s) = (1/8) (1-s)^3 (8 + 9 s + 3 s^2)
    cubic = [Fraction(1), Fraction(-3), Fraction(3), Fraction(-1)]  # (1-s)^3
    quad = [Fraction(8), Fraction(9), Fraction(3)]
    prod = [Fraction(0)] * (len(cubic) + len(quad) - 1)
    for i, ca in enumerate(cubic):
        for j, cb in enumerate(quad):
            prod[i + j] += ca * cb
    prod = [z / 8 for z in prod]
    # 1 - f = 1 - (15/8) s + 0 s^2 + (10/8) s^3 + 0 s^4 - (3/8) s^5
    target = [Fraction(1), Fraction(-15, 8), Fraction(0), Fraction(10, 8), Fraction(0), Fraction(-3, 8)]
    check(prod == target, "A2 triple-root factorization")
    # On [0, 1], (1/8)(8+9s+3s^2) ≤ 5/2, with equality at s = 1.
    # 8 + 9 s + 3 s^2 ≤ 20  <=>  3 s^2 + 9 s - 12 ≤ 0  <=>  s^2 + 3 s - 4 ≤ 0
    # <=> (s+4)(s-1) ≤ 0, true for every s in [0, 1].
    for s in (Fraction(0), Fraction(1), Fraction(1, 2), Fraction(80, 81)):
        factor = (Fraction(8) + 9 * s + 3 * s * s) / 8
        check(factor <= Fraction(5, 2), "cubic envelope factor")
        if s != 1:
            gap = 1 - horner(a, b, c, s)
            check(gap == factor * (1 - s) ** 3, "pointwise factorization")
            check(gap <= Fraction(5, 2) * (1 - s) ** 3, "cubic convergence bound")


def prove_binary64_nearest() -> None:
    """Each published decimal is at most half an ulp from its binary64 value,
    and the other neighbour is at least as far (ties resolved toward even)."""
    for rows in (_CERT6_DEC, _CERT7_DEC, _CERT8_DEC):
        for triple in rows:
            for text in triple:
                exact = Fraction(text)
                dy = round_binary64(exact)
                e = floor_log2(abs(dy))
                ulp = Fraction(1, 1 << (52 - e)) if 52 - e >= 0 else Fraction(1 << (e - 52))
                # ulp of the binade is 2^{e-52}.
                ulp = Fraction(1) * (Fraction(1 << (e - 52)) if e >= 52 else Fraction(1, 1 << (52 - e)))
                err = abs(exact - dy)
                check(err <= ulp / 2, "decimal is not within half an ulp of the dyadic")


def lift_edge(
    steps: tuple[tuple[Fraction, Fraction, Fraction], ...],
    crit_table: tuple[tuple[Crit, ...], ...],
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    """Return (point_below, point_above, tail, witness_upper).

    On ``[tail, 80/81]`` the image lower bound is ≥ 99/100.
    ``point_below`` is a dyadic with a certified F-upper-bound < 99/100.
    ``point_above`` is a dyadic with a certified F-lower-bound ≥ 99/100.
    """
    lo = Fraction(0)
    hi = U_MAX
    for _ in range(40):
        mid = (lo + hi) / 2
        img = compose(steps, crit_table, mid, U_MAX)[-1]
        if img[0] >= LIFT_LEVEL:
            hi = mid
        else:
            lo = mid
    tail_img = compose(steps, crit_table, hi, U_MAX)[-1]
    check(tail_img[0] >= LIFT_LEVEL, "lift tail lower bound")

    # Pointwise bracket, independent of the tail image.
    below = Fraction(0)
    above = U_MAX
    below_hi = Fraction(0)
    above_ok = False
    for _ in range(36):
        mid = snap_down((below + above) / 2, 48)
        if mid <= below or mid >= above:
            break
        y_lo, y_hi = eval_steps_enc(steps, mid, PREC)
        if y_hi < LIFT_LEVEL:
            below, below_hi = mid, y_hi
        elif y_lo >= LIFT_LEVEL:
            above = mid
            above_ok = True
        else:
            break
    check(below > 0 and below_hi < LIFT_LEVEL, "no point witness with F < 0.99")
    if above_ok:
        y_above_lo, _y_above_hi = eval_steps_enc(steps, above, PREC)
        check(y_above_lo >= LIFT_LEVEL, "pointwise lift upper witness")
    else:
        above = hi
    return below, above, hi, below_hi


def certify() -> dict:
    prove_a2()
    prove_binary64_nearest()
    codes = e4m3_codepoints()
    prove_quantizers(codes)

    lines: list[str] = []
    report: dict = {"schedules": {}}

    def emit(text: str = "") -> None:
        lines.append(text)

    emit("EXACT RATIONAL-INTERVAL NS CERTIFICATE  (Fraction/int only)")
    emit(f"PREC=2^{-PREC}  SQRT_PREC=2^{-SQRT_PREC}")
    emit(f"MARGIN=81/80  U_MAX=80/81  BAND=[1/250, 80/81]  CAP=102/100000")
    emit(f"EPS_PLAIN=1/32  EPS_SPLIT=1/1024  EPS_BF16=1/512")
    emit(f"9.75e-4=39/40000=1/1024-1/640000  so 39/40000 < 1/1024 < 1/512")
    emit()

    for name, steps, preset_k in SCHEDULES:
        crit_table = tuple(critical_points(a, b, c)[1] for a, b, c in steps)
        discs = tuple(critical_points(a, b, c)[0] for a, b, c in steps)
        band_imgs = compose(steps, crit_table, BAND_LO, U_MAX)
        norm_imgs = compose(steps, crit_table, Fraction(0), U_MAX)
        # One-step images on the polynomial domain [0, 81/80]. The composition
        # is certified on the normalized singular-value interval [0, 80/81];
        # past 1/margin the later quintics are not an S4 envelope.
        one_step_wide = tuple(
            range_p(a, b, c, Fraction(0), DOMAIN_HI, crits)
            for (a, b, c), crits in zip(steps, crit_table)
        )
        final = band_imgs[-1]
        err = band_error(final[0], final[1])
        below, above, tail, below_hi = lift_edge(steps, crit_table)
        # Endpoint enclosures. A lower bound on |F-1| is the distance from 1
        # to the enclosure, when the enclosure does not contain 1.
        y_lo_pt = eval_steps_enc(steps, BAND_LO, PREC)
        y_hi_pt = eval_steps_enc(steps, U_MAX, PREC)
        def _gap(enc: tuple[Fraction, Fraction]) -> Fraction:
            lo_y, hi_y = enc
            if hi_y < 1:
                return 1 - hi_y
            if lo_y > 1:
                return lo_y - 1
            return Fraction(0)
        err_lower = max(_gap(y_lo_pt), _gap(y_hi_pt))
        peaks = tuple(max(abs(im[0]), abs(im[1])) for im in norm_imgs)
        one_step_peaks = tuple(max(abs(im[0]), abs(im[1])) for im in one_step_wide)

        emit(f"== {name}  steps={len(steps)}  preset residual_steps={preset_k}")
        emit(f"band image [{dec(final[0])}, {dec(final[1])}]")
        emit(f"band_err_upper={dec(err)}  fraction={err.numerator}/{err.denominator}")
        emit(f"endpoint |F-1| witness lower={dec(err_lower)}")
        emit(f"F(1/250) in [{dec(y_lo_pt[0])}, {dec(y_lo_pt[1])}]")
        emit(f"F(80/81) in [{dec(y_hi_pt[0])}, {dec(y_hi_pt[1])}]")
        check(final[0] <= y_lo_pt[1] and y_lo_pt[0] <= final[1], "band image missed F(1/250)")
        check(final[0] <= y_hi_pt[1] and y_hi_pt[0] <= final[1], "band image missed F(80/81)")
        check(err <= BAND_CAP, f"{name} exact band error exceeds 1.02e-3")
        emit(f"lift point below s={dec(below, 12)}  F_upper={dec(below_hi, 12)}")
        emit(f"lift point above s={dec(above, 12)}")
        emit(f"lift tail s<={dec(tail, 12)}  => F>=99/100 on [tail, 80/81]")
        emit("intermediate peaks |sigma_k| on [0, 80/81], and one-step max on [0, 81/80]:")
        for k, (pk, pw) in enumerate(zip(peaks, one_step_peaks), 1):
            emit(f"  k={k}  M={dec(pk, 12)}  one_step_[0,81/80]={dec(pw, 12)}")
            check(norm_imgs[k - 1][1] <= pk, "peak indexing")

        emit("critical-point witnesses (positive s, enclosure width ≤ 2^{-80} + snap):")
        for t, ((a, b, c), disc, crits) in enumerate(zip(steps, discs, crit_table), 1):
            jet1 = horner(a, b, c, Fraction(1))
            jetp = deriv(a, b, c, Fraction(1))
            jetpp = second(b, c, Fraction(1))
            emit(
                f"  step {t}  a={a}  b={b}  c={c}"
            )
            emit(
                f"    p(1)={jet1} ({dec(jet1)})  p'(1)={jetp} ({dec(jetp)})  p''(1)={jetpp} ({dec(jetpp)})"
            )
            emit(f"    disc={disc}  ({dec(disc) if abs(disc) < 10**12 else 'bits=' + str(abs(disc.numerator).bit_length())})")
            if not crits:
                emit("    no positive critical point")
            for cr in crits:
                emit(
                    f"    s in [{cr.s_lo}, {cr.s_hi}]  ({dec(cr.s_lo, 12)})"
                    f"  {cr.kind}  p in [{cr.p_lo}, {cr.p_hi}] ({dec(cr.p_lo)})"
                )

        if name == "CERT8_ROBUST":
            a, b, c = steps[-1]
            da, db, dc = a - A2[0], b - A2[1], c - A2[2]
            emit("A2 proximity of step 8 versus (15/8, -10/8, 3/8):")
            emit(f"  da={da} ({dec(da)})")
            emit(f"  db={db} ({dec(db)})")
            emit(f"  dc={dc} ({dec(dc)})")
            p1 = horner(a, b, c, Fraction(1))
            dp1 = deriv(a, b, c, Fraction(1))
            ddp1 = second(b, c, Fraction(1))
            emit(f"  p(1)-1={p1 - 1} ({dec(p1 - 1)})")
            emit(f"  p'(1)={dp1} ({dec(dp1)})")
            emit(f"  p''(1)={ddp1} ({dec(ddp1)})")
            check(abs(da) < Fraction(1, 10**7), "A2 a proximity")
            check(abs(db) < Fraction(1, 10**7), "A2 b proximity")
            check(abs(dc) < Fraction(1, 10**7), "A2 c proximity")

        # Safety factor. BAND is evaluated on the band; SCALE on [0, 80/81].
        safety = {}
        emit("safety s(k, m): largest S with ε_t = S·ε_q(format)·2^{24}/(2^{24}-m)")
        emit("  format = split on steps 1..k, plain E4M3 after. Bracket [lo, hi).")
        for contract, domain in (
            ("BAND", (BAND_LO, U_MAX)),
            ("SCALE", (Fraction(0), U_MAX)),
        ):
            emit(f"  contract {contract}")
            safety[contract] = {}
            for m in M_GEMM:
                row = {}
                # Full, preset, off, and the threshold scan.
                ks = sorted(set([0, preset_k, len(steps)] + list(range(len(steps) + 1))))
                best = None
                for k in ks:
                    lo_s, hi_s = max_safety(
                        steps, crit_table, domain, k, m, contract, peaks if contract == "SCALE" else None
                    )
                    row[k] = (lo_s, hi_s)
                    passed = lo_s >= SAFETY_MIN
                    if passed and best is None:
                        best = k
                    emit(
                        f"    m={m} k={k}  s in [{dec(lo_s, 8)}, {dec(hi_s, 8)}]"
                        f"  {'PASS' if passed else 'FAIL'} s>=33/10"
                    )
                # Minimal k that passes, scanning every k (ks is already all).
                safety[contract][m] = {"rows": row, "min_k": best}
                if best is None:
                    emit(f"    threshold m={m}: NO residual count reaches s>=33/10")
                else:
                    emit(f"    threshold m={m}: minimal residual_steps k={best}")
        emit()

        report["schedules"][name] = {
            "band": final,
            "band_err_upper": err,
            "band_err_witness": err_lower,
            "lift_below": below,
            "lift_above": above,
            "lift_tail": tail,
            "peaks": peaks,
            "one_step_peaks": one_step_peaks,
            "safety": safety,
            "preset_k": preset_k,
        }

    canonical = []
    for name, _, _ in SCHEDULES:
        block = report["schedules"][name]
        canonical.append(name)
        canonical.append(str(block["band_err_upper"]))
        canonical.append(str(block["lift_tail"]))
        canonical.append(",".join(str(p) for p in block["peaks"]))
        for contract in ("BAND", "SCALE"):
            for m in M_GEMM:
                info = block["safety"][contract][m]
                canonical.append(f"{contract}:{m}:k*={info['min_k']}")
                for k, (lo_s, hi_s) in sorted(info["rows"].items()):
                    canonical.append(f"{k}:{lo_s}:{hi_s}")
    digest = hashlib.sha256("\n".join(canonical).encode("utf-8")).hexdigest()
    emit(f"SHA256 {digest}")
    report["sha256"] = digest
    report["text"] = "\n".join(lines)
    return report


def main() -> None:
    report = certify()
    print(report["text"])
    print("CERTIFICATE_OK")


if __name__ == "__main__":
    main()
