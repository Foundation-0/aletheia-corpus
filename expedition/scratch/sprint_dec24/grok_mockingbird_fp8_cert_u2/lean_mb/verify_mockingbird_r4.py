#!/usr/bin/env python3
"""Independent R4 audit of the Mockingbird LPI-495 U-2 deliverables.

Exact Fraction / int arithmetic only. No peer module is imported.
Failures raise AssertionError. Three interpreter modes must print the same bytes:
  python3 -I -B
  python3 -I -O -B
  python3 -I -B -W error
"""

from __future__ import annotations

import ast
import hashlib
import math
from fractions import Fraction
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
NEON = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
    "portal_ring_jan01_lpi495_arnold_vassiliev/neon_raw"
)
P = 256
SCALE = 1 << P
INT64_MAX = (1 << 63) - 1
A2 = (Fraction(15, 8), Fraction(-10, 8), Fraction(3, 8))
BAND_LO = Fraction(1, 250)
BAND_HI = Fraction(80, 81)
WINDOW = Fraction(102, 100000)  # printed class-S4 band 1.02e-3
TARGET_LIFT = Fraction(99, 100)


def need(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def bare_assert_count(path: Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    return sum(isinstance(node, ast.Assert) for node in ast.walk(tree))


def fdiv_floor(num: int, den: int) -> int:
    if num >= 0:
        return num // den
    return -(((-num) + den - 1) // den)


def fdiv_ceil(num: int, den: int) -> int:
    if num >= 0:
        return (num + den - 1) // den
    return -((-num) // den)


def ceil_frac(value: Fraction) -> int:
    num, den = value.numerator, value.denominator
    if num >= 0:
        return (num + den - 1) // den
    return -((-num) // den)


def q_down(value: Fraction) -> int:
    return fdiv_floor(value.numerator * SCALE, value.denominator)


def q_up(value: Fraction) -> int:
    return fdiv_ceil(value.numerator * SCALE, value.denominator)


def add_iv(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int]:
    return (left[0] + right[0], left[1] + right[1])


def mul_iv(left: tuple[int, int], right: tuple[int, int]) -> tuple[int, int]:
    products = (
        left[0] * right[0],
        left[0] * right[1],
        left[1] * right[0],
        left[1] * right[1],
    )
    lo, hi = min(products), max(products)
    return (fdiv_floor(lo, SCALE), fdiv_ceil(hi, SCALE))


def const_iv(value: int) -> tuple[int, int]:
    return (value, value)


def eval_quint(a: int, b: int, c: int, iv: tuple[int, int]) -> tuple[int, int]:
    square = mul_iv(iv, iv)
    inner = mul_iv(const_iv(c), square)
    inner = add_iv(inner, const_iv(b))
    inner = mul_iv(inner, square)
    inner = add_iv(inner, const_iv(a))
    return mul_iv(inner, iv)


def sqrt_enclosure(value: Fraction, bits: int = 220) -> tuple[Fraction, Fraction]:
    need(value >= 0, "sqrt of a negative")
    if value == 0:
        return Fraction(0), Fraction(0)
    scale = 1 << bits
    num = value.numerator * scale * scale
    den = value.denominator
    root = math.isqrt(num // den)
    while root * root * den > num:
        root -= 1
    while (root + 1) * (root + 1) * den <= num:
        root += 1
    lo = Fraction(root, scale)
    if root * root * den == num:
        return lo, lo
    return lo, Fraction(root + 1, scale)


def quad_roots(aa: Fraction, bb: Fraction, cc: Fraction) -> list[tuple[Fraction, Fraction]]:
    if aa == 0:
        if bb == 0:
            return []
        root = -cc / bb
        return [(root, root)]
    disc = bb * bb - 4 * aa * cc
    if disc < 0:
        return []
    sd_lo, sd_hi = sqrt_enclosure(disc)
    roots = []
    for sign in (1, -1):
        ends = [(-bb + sign * sd) / (2 * aa) for sd in (sd_lo, sd_hi)]
        roots.append((min(ends), max(ends)))
    return roots


def _pos_image(
    a: Fraction, b: Fraction, c: Fraction,
    lo: Fraction, hi: Fraction,
    ai: int, bi: int, ci: int,
) -> tuple[int, int]:
    ends = [eval_quint(ai, bi, ci, (q_down(x), q_up(x))) for x in (lo, hi)]
    lo_i = min(ends[0][0], ends[1][0])
    hi_i = max(ends[0][1], ends[1][1])
    u_lo = lo * lo
    u_hi = hi * hi
    for root_lo, root_hi in quad_roots(5 * c, 3 * b, a):
        left = root_lo if root_lo > u_lo else u_lo
        right = root_hi if root_hi < u_hi else u_hi
        if left > right:
            continue
        s_lo, _ = sqrt_enclosure(left if left > 0 else Fraction(0))
        _, s_hi = sqrt_enclosure(right if right > 0 else Fraction(0))
        if s_hi < lo or s_lo > hi:
            continue
        if s_lo < lo:
            s_lo = lo
        if s_hi > hi:
            s_hi = hi
        image = eval_quint(ai, bi, ci, (q_down(s_lo), q_up(s_hi)))
        if image[0] < lo_i:
            lo_i = image[0]
        if image[1] > hi_i:
            hi_i = image[1]
    return lo_i, hi_i


def quint_image(
    a: Fraction, b: Fraction, c: Fraction,
    lo: Fraction, hi: Fraction,
    ai: int, bi: int, ci: int,
) -> tuple[int, int]:
    if hi < lo:
        lo, hi = hi, lo
    if lo >= 0:
        return _pos_image(a, b, c, lo, hi, ai, bi, ci)
    if hi <= 0:
        pos_lo, pos_hi = _pos_image(a, b, c, -hi, -lo, ai, bi, ci)
        return -pos_hi, -pos_lo
    neg_lo, neg_hi = _pos_image(a, b, c, Fraction(0), -lo, ai, bi, ci)
    pos_lo, pos_hi = _pos_image(a, b, c, Fraction(0), hi, ai, bi, ci)
    return min(-neg_hi, pos_lo), max(-neg_lo, pos_hi)


def prep_schedule(steps: tuple[tuple[Fraction, Fraction, Fraction], ...]):
    prepared = []
    for a, b, c in steps:
        ai, bi, ci = q_down(a), q_down(b), q_down(c)
        need(Fraction(ai, SCALE) == a, "coefficient does not fit in the fixed point")
        need(q_up(a) == ai and q_up(b) == bi and q_up(c) == ci, "coefficient rounding")
        prepared.append((a, b, c, ai, bi, ci))
    return tuple(prepared)


def image_under(prepared, lo: Fraction, hi: Fraction, radii: tuple[Fraction, ...]) -> tuple[Fraction, Fraction]:
    need(len(radii) == len(prepared), "radius count")
    cur_lo, cur_hi = lo, hi
    for (a, b, c, ai, bi, ci), radius in zip(prepared, radii):
        ilo, ihi = quint_image(a, b, c, cur_lo, cur_hi, ai, bi, ci)
        cur_lo = Fraction(ilo, SCALE) - radius
        cur_hi = Fraction(ihi, SCALE) + radius
    return cur_lo, cur_hi


def inside_window(lo: Fraction, hi: Fraction) -> bool:
    return lo >= 1 - WINDOW and hi <= 1 + WINDOW


def pow2(exp: int) -> Fraction:
    if exp >= 0:
        return Fraction(1 << exp)
    return Fraction(1, 1 << -exp)


def floor_log2(value: Fraction) -> int:
    need(value > 0, "log2 domain")
    exp = (value.numerator.bit_length() - 1) - (value.denominator.bit_length() - 1)
    while pow2(exp) > value:
        exp -= 1
    while pow2(exp + 1) <= value:
        exp += 1
    return exp


def rn_even(value: Fraction, step: Fraction) -> Fraction:
    units = value / step
    quot, rem = divmod(units.numerator, units.denominator)
    den = units.denominator
    if 2 * rem < den:
        tick = quot
    elif 2 * rem > den:
        tick = quot + 1
    else:
        tick = quot if quot % 2 == 0 else quot + 1
    return tick * step


def quantize_e4m3(value: Fraction) -> Fraction:
    sign = 1
    mag = value
    if mag < 0:
        sign = -1
        mag = -mag
    if mag >= 448:
        return sign * Fraction(448)
    if mag < Fraction(1, 64):
        quantized = rn_even(mag, Fraction(1, 512))
    else:
        exp = floor_log2(mag)
        if exp > 8:
            exp = 8
        step = pow2(exp - 3)
        quantized = rn_even(mag, step)
    if quantized > 448:
        quantized = Fraction(448)
    return sign * quantized


def two_slice(value: Fraction) -> Fraction:
    primary = quantize_e4m3(value)
    residual = quantize_e4m3((value - primary) * 64)
    return primary + residual * Fraction(1, 64)


def e4m3_positives() -> list[Fraction]:
    values = [Fraction(0)]
    for mant in range(1, 8):
        values.append(Fraction(mant, 512))
    for exp in range(-6, 9):
        for mant in range(8):
            value = Fraction(8 + mant, 8) * pow2(exp)
            if value <= 448:
                values.append(value)
    return sorted(set(values))


def max_abs_on_cells(lo: Fraction, hi: Fraction, quant) -> Fraction:
    """Supremum of |x - quant(x)| on [lo, hi] from the decision breakpoints."""
    points = e4m3_positives()
    breaks = {lo, hi}
    step = Fraction(1, 16)
    grid = Fraction(1, 2)
    while grid < 1:
        nxt = grid + step
        mid = (grid + nxt) / 2
        if lo < mid < hi:
            breaks.add(mid)
        grid = nxt
    # Residual decision boundaries pulled back through every primary cell.
    mids = []
    for left, right in zip(points, points[1:]):
        mids.append((left + right) / 2)
    cells = []
    grid = Fraction(1, 2)
    while grid < 1:
        nxt = grid + step
        mid = (grid + nxt) / 2
        cells.append((grid, mid, grid))
        cells.append((mid, nxt, nxt))
        grid = nxt
    for left, right, primary in cells:
        a = left if left > lo else lo
        b = right if right < hi else hi
        if a >= b:
            continue
        r_left = (a - primary) * 64
        r_right = (b - primary) * 64
        r_lo, r_hi = (r_left, r_right) if r_left <= r_right else (r_right, r_left)
        for mid in mids:
            if r_lo < mid < r_hi or r_lo < -mid < r_hi:
                for signed in (mid, -mid):
                    if r_lo < signed < r_hi:
                        breaks.add(primary + signed * Fraction(1, 64))
        breaks.add(a)
        breaks.add(b)
    ordered = sorted(x for x in breaks if lo <= x <= hi)
    best = Fraction(0)
    for point in ordered:
        err = abs(point - quant(point))
        if err > best:
            best = err
    for left, right in zip(ordered, ordered[1:]):
        if right == left:
            continue
        mid = (left + right) / 2
        held = quant(mid)
        for end in (left, right):
            err = abs(end - held)
            if err > best:
                best = err
    return best


def poly_mul(left: list[Fraction], right: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return out


def poly_scale(poly: list[Fraction], factor: Fraction) -> list[Fraction]:
    return [factor * coef for coef in poly]


def prove_a2() -> None:
    one_minus_s = [Fraction(1), Fraction(-1)]
    cube = poly_mul(poly_mul(one_minus_s, one_minus_s), one_minus_s)
    factor = [Fraction(8), Fraction(9), Fraction(3)]
    product = poly_scale(poly_mul(cube, factor), Fraction(1, 8))
    # 1 - f(s) = 1 - (15/8)s + (10/8)s^3 - (3/8)s^5
    target = [
        Fraction(1),
        Fraction(-15, 8),
        Fraction(0),
        Fraction(10, 8),
        Fraction(0),
        Fraction(-3, 8),
    ]
    need(product == target, "A2 triple-root factorization")
    a, b, c = A2
    need(a + b + c == 1, "f(1) != 1")
    # f'(s) = 15/8 - (30/8)s^2 + (15/8)s^4 = (15/8)(1 - s^2)^2
    deriv = poly_mul([Fraction(1), Fraction(0), Fraction(-1)], [Fraction(1), Fraction(0), Fraction(-1)])
    deriv = poly_scale(deriv, Fraction(15, 8))
    need(deriv == [Fraction(15, 8), Fraction(0), Fraction(-30, 8), Fraction(0), Fraction(15, 8)], "f'")
    need(sum(deriv) == 0, "f'(1) != 0")
    second = [Fraction(0), Fraction(-60, 8), Fraction(0), Fraction(60, 8)]
    # Direct second derivative at 1: f''(s) = -(60/8)s + (60/8)s^3, f''(1) = 0.
    need(Fraction(-60, 8) + Fraction(60, 8) == 0, "f''(1) != 0")
    # 3u^2 - 10u + 15 has negative discriminant and positive leading coefficient.
    disc = Fraction(100) - Fraction(180)  # (10)^2 - 4*3*15, after clearing the /8
    need(disc < 0, "quadratic factor of f(s)/s changes sign")
    # (8+9s+3s^2) <= 20 on [0, 1] because 20 - (8+9s+3s^2) = 3(1-s)(s+4).
    # Checked as a polynomial identity:
    gap = poly_mul([Fraction(1), Fraction(-1)], [Fraction(4), Fraction(1)])
    gap = poly_scale(gap, Fraction(3))
    need(gap == [Fraction(12), Fraction(-9), Fraction(-3)], "slack polynomial")
    need(Fraction(20, 8) == Fraction(5, 2), "cubic coefficient")


def prove_int64() -> dict[str, int]:
    # Largest finite fp32 in the frexp binade [2^{e-1}, 2^e) is (2 - 2^{-23}) 2^{e-1}.
    # Its scaled square is 2^{40} - 2^{17} + 2^{-8} in every normal binade.
    for exp in (1, 5, 12):
        value = Fraction((1 << 24) - 1, 1 << 23) * pow2(exp - 1)
        scaled = value * value * pow2(40 - 2 * exp)
        need(scaled == Fraction((1 << 40) - (1 << 17), 1) + Fraction(1, 256), "max term closed form")
    term = (1 << 40) - (1 << 17) + 1
    need(ceil_frac(Fraction((1 << 40) - (1 << 17), 1) + Fraction(1, 256)) == term, "ceil of max term")
    need((1 << 23) * term <= INT64_MAX < ((1 << 23) + 1) * term, "flat N_max")
    chunk = 4096 * term
    need(chunk < INT64_MAX, "one full chunk overflows")
    shift = 10
    contrib = (chunk + (1 << shift) - 1) >> shift
    full_chunks, room = divmod(INT64_MAX, contrib)
    partial = 0
    partial_fit = 0
    for count in range(0, 4096):
        piece = (count * term + (1 << shift) - 1) >> shift
        if piece <= room:
            partial = count
            partial_fit = piece
    need(full_chunks * contrib + partial_fit <= INT64_MAX, "shifted total")
    if partial + 1 < 4096:
        nxt = ((partial + 1) * term + (1 << shift) - 1) >> shift
        need(full_chunks * contrib + nxt > INT64_MAX, "shifted N_max is not maximal")
    # Order independence of integer addition, including a fixed list of 100 permutations.
    base = [((i * i * 17 + 3) % 1000) - 500 for i in range(24)]
    exact = sum(base)
    state = 20270101

    def lcg(seed: int) -> int:
        return (1103515245 * seed + 12345) % (1 << 31)

    def permute(items: list[int], seed: int) -> tuple[list[int], int]:
        out = list(items)
        for i in range(len(out) - 1, 0, -1):
            seed = lcg(seed)
            j = seed % (i + 1)
            out[i], out[j] = out[j], out[i]
        return out, seed

    for _ in range(100):
        shuffled, state = permute(base, state)
        need(sum(shuffled) == exact, "permutation changed the integer sum")
    # All binary parenthesizations are the same sum; adjacent transpositions generate S_n.
    for i in range(len(base) - 1):
        swapped = list(base)
        swapped[i], swapped[i + 1] = swapped[i + 1], swapped[i]
        need(sum(swapped) == exact, "adjacent transposition")
    # Sandwich on a rational chunk with a shared frexp exponent.
    values = [Fraction(k, 7) for k in range(-12, 13) if k != 0]
    peak = max(abs(v) for v in values)
    # frexp: peak = m * 2^e with m in [1/2, 1), so e = floor_log2(peak) + 1.
    frexp_exp = floor_log2(peak) + 1
    scale = pow2(40 - 2 * frexp_exp)
    terms = [ceil_frac(v * v * scale) for v in values]
    lifted = Fraction(sum(terms), 1) / scale
    sum_sq = sum((v * v for v in values), Fraction(0))
    gap = Fraction(len(values), 1) / scale
    need(sum_sq <= lifted < sum_sq + gap, "ceiling sandwich")
    need(all(0 <= t <= term for t in terms), "rational terms exceed the fp32 maximum")
    return {
        "term_max": term,
        "n_max_flat": 1 << 23,
        "n_max_shifted": full_chunks * 4096 + partial,
        "shifted_chunks": full_chunks,
        "shifted_partial": partial,
        "shifted_contrib": contrib,
        "chunk_sum_max": chunk,
    }


def prove_quantizers() -> dict[str, Fraction]:
    positives = e4m3_positives()
    need(positives[-1] == 448, "E4M3 max")
    need(positives[0] == 0, "E4M3 zero")
    unit = [v for v in positives if Fraction(1, 2) <= v <= 1]
    need(unit[0] == Fraction(1, 2) and unit[-1] == 1, "unit endpoints")
    need(all(b - a == Fraction(1, 16) for a, b in zip(unit, unit[1:])), "unit spacing")
    plain = max_abs_on_cells(Fraction(1, 2), Fraction(1), quantize_e4m3)
    split = max_abs_on_cells(Fraction(1, 2), Fraction(1), two_slice)
    witness = Fraction(529, 1024)
    need(abs(witness - two_slice(witness)) == Fraction(1, 1024), "2-slice witness")
    need(plain == Fraction(1, 32), "plain E4M3 max on [1/2, 1]")
    need(split == Fraction(1, 1024), "2-slice max on [1/2, 1]")
    need(split > Fraction(975, 1_000_000), "9.75e-4 does not cover the attained error")
    need(split < Fraction(1, 512), "2-slice does not beat 2^{-9}")
    # Tie at the plain midpoint 17/32 rounds to the even codepoint 1/2.
    tie = Fraction(17, 32)
    need(quantize_e4m3(tie) == Fraction(1, 2), "E4M3 tie")
    need(abs(tie - quantize_e4m3(tie)) == Fraction(1, 32), "plain error attained")
    return {"plain": plain, "split": split}


def load_schedules() -> dict[str, tuple[tuple[Fraction, Fraction, Fraction], ...]]:
    text = (NEON / "mb_schedules.py").read_text(encoding="utf-8")
    tree = ast.parse(text)
    found = {}
    for node in tree.body:
        if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
            name = node.target.id
            if name in ("CERT6_ROBUST", "CERT7_ROBUST", "CERT8_ROBUST"):
                raw = ast.literal_eval(node.value)
                found[name] = tuple(tuple(Fraction(v) for v in step) for step in raw)
    need(set(found) == {"CERT6_ROBUST", "CERT7_ROBUST", "CERT8_ROBUST"}, "schedule tables")
    checks = (NEON / "verify_lpi495_checks.py").read_text(encoding="utf-8")
    check_tree = ast.parse(checks)
    mirrored = {}
    for node in check_tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name in ("CERT6", "CERT7", "CERT8"):
                raw = ast.literal_eval(node.value)
                mirrored[name] = tuple(tuple(Fraction(v) for v in step) for step in raw)
    for short, full in (("CERT6", "CERT6_ROBUST"), ("CERT7", "CERT7_ROBUST"), ("CERT8", "CERT8_ROBUST")):
        need(mirrored[short] == found[full], f"{short} drifted from mb_schedules.py")
    return found


def parse_ns16() -> dict[str, int | Fraction]:
    text = (NEON / "mb_ns16_schedule.py").read_text(encoding="utf-8")
    need("from mockingbird.schedules import CERT6_ROBUST, CERT7_ROBUST, CERT8_ROBUST, Schedule" in text, "schedule import")
    need("def chunk_norm(" in text and "the int64 sum has no order" in text, "chunk_norm order claim")
    need("RESID_EXP = 6" in text and "FP8_DOWN_EXP = 6" in text, "residual exponent")
    tree = ast.parse(text)
    values: dict[str, object] = {}

    def eval_node(node: ast.AST):
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float, str)):
            if isinstance(node.value, float):
                return Fraction(node.value)
            return node.value
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -eval_node(node.operand)
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Pow)):
            left = eval_node(node.left)
            right = eval_node(node.right)
            if isinstance(node.op, ast.Add):
                return left + right
            need(isinstance(right, int) and right >= 0, "exponent")
            return left ** right
        if isinstance(node, ast.Name) and node.id in values:
            return values[node.id]
        if isinstance(node, ast.Tuple):
            return tuple(eval_node(elt) for elt in node.elts)
        raise AssertionError("unsupported schedule expression")

    wanted = {
        "STORE_LIMIT_LOG2", "EXP_CLAMP", "ORTHO_MARGIN", "ORTHO_EPS",
        "ROUNDING_MARGIN", "U_MARGIN", "GRAM_BOUND_MARGIN", "S4_FRACTION_BITS",
        "S4_TERM_LIMIT", "S4_ROUND_SHIFT", "NORM_CHUNK", "NORM_BITS", "NORM_SHIFT",
        "NORM_TERM_CAP", "NORM_LANES", "RESID_EXP", "FP8_DOWN_EXP", "MIN_STEPS",
        "MAX_STEPS", "SCHEDULE_FIELDS", "STEP_FIELDS", "COEF_FIELDS",
    }
    for node in tree.body:
        target = None
        expr = None
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            target, expr = node.targets[0].id, node.value
        elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
            target, expr = node.target.id, node.value
        if target in wanted and expr is not None:
            values[target] = eval_node(expr)
    need(wanted <= set(values), "missing ns16 constants")
    need(values["NORM_BITS"] == 40, "NORM_BITS")
    need(values["NORM_CHUNK"] == 4096, "NORM_CHUNK")
    need(values["NORM_SHIFT"] == 10, "NORM_SHIFT")
    need(values["NORM_LANES"] == 1024, "NORM_LANES")
    need(values["RESID_EXP"] == 6 and values["FP8_DOWN_EXP"] == 6, "RESID")
    need(values["MIN_STEPS"] == 1 and values["MAX_STEPS"] == 8, "step range")
    need(values["S4_FRACTION_BITS"] == 32 and values["S4_ROUND_SHIFT"] == 22, "S4")
    need(values["S4_TERM_LIMIT"] == Fraction(1 << 62), "S4 term limit")
    need(values["NORM_TERM_CAP"] == Fraction(1 << 41), "norm cap")
    need(len(values["SCHEDULE_FIELDS"]) == 6, "schedule fields")
    need(len(values["STEP_FIELDS"]) == 5, "step fields")
    need(len(values["COEF_FIELDS"]) == 5, "coef fields")
    need(values["STORE_LIMIT_LOG2"] == 14 and values["EXP_CLAMP"] == 200, "exponent clamp")
    sched_text = (NEON / "mb_schedules.py").read_text(encoding="utf-8")
    need("The certificate assumes the split in each step." in sched_text, "split assumption")
    need("has measured errors only." in sched_text, "partial split caveat")
    need("s >= 4 for a short side m <= 2048 and s >= 3.3 at m = 7168" in sched_text, "class S4 text")
    need("1.02e-3" in sched_text and "band error" in sched_text, "class band")
    need("overshoot of at most 1.00102" in sched_text, "class overshoot")
    fp16 = (NEON / "mb_ns_fp16.py").read_text(encoding="utf-8")
    need("preset of CERT6_ROBUST is a" in fp16 and "measurement" in fp16, "CERT6 preset")
    spec = (NEON / "mb_ns_fp16_spec.py").read_text(encoding="utf-8")
    need("PRESET_RESIDUAL_STEPS = 3" in spec, "preset constant")
    return values  # type: ignore[return-value]


def decimal_ball(text: str) -> tuple[Fraction, Fraction]:
    body = text.strip().lower()
    if "e" in body:
        mant, exp_s = body.split("e")
        exp = int(exp_s)
    else:
        mant, exp = body, 0
    decimals = len(mant.split(".")[1]) if "." in mant else 0
    center = Fraction(mant) * (Fraction(10) ** exp)
    half = Fraction(1, 2) * (Fraction(10) ** (exp - decimals))
    return center, half


def matches_printed(value: Fraction, text: str) -> bool:
    center, half = decimal_ball(text)
    return abs(value - center) <= half


def rho_bounds(prepared) -> tuple[Fraction, Fraction]:
    """Largest uniform radius proved inside the class window, and the next dyadic that exits."""
    lo, hi = Fraction(0), Fraction(1, 64)
    ok_radius = Fraction(0)
    for _ in range(48):
        mid = (lo + hi) / 2
        image_lo, image_hi = image_under(prepared, BAND_LO, BAND_HI, (mid,) * len(prepared))
        if inside_window(image_lo, image_hi):
            ok_radius = mid
            lo = mid
        else:
            hi = mid
    return ok_radius, hi


def lift_edge(prepared) -> tuple[Fraction, Fraction]:
    width = Fraction(2, 100) / 256
    first = None
    for i in range(256):
        a = width * i
        b = a + width
        image_lo, image_hi = image_under(prepared, a, b, (Fraction(0),) * len(prepared))
        if image_hi >= TARGET_LIFT:
            first = (a, b, image_lo, image_hi)
            break
    need(first is not None, "lift edge not found")
    a, b = first[0], first[1]
    while b - a > Fraction(1, 1 << 30):
        mid = (a + b) / 2
        _, hi = image_under(prepared, a, mid, (Fraction(0),) * len(prepared))
        if hi >= TARGET_LIFT:
            b = mid
        else:
            a = mid
    _, below_hi = image_under(prepared, Fraction(0), a, (Fraction(0),) * len(prepared))
    need(below_hi < TARGET_LIFT, "lift enclosure is not a lower bound")
    _, above_hi = image_under(prepared, a, b, (Fraction(0),) * len(prepared))
    need(above_hi >= TARGET_LIFT, "lift enclosure missed the crossing")
    return a, b


def derivative_at_zero(steps) -> Fraction:
    gain = Fraction(1)
    for a, _b, _c in steps:
        gain *= a
    return gain


def audit_kernel(schedules) -> list[str]:
    path = ROOT / "kernels" / "mockingbird_int64_fp8_engine.py"
    lines = [f"kernel.present={1 if path.is_file() else 0}"]
    if not path.is_file():
        lines.append("kernel.sha256=MISSING")
        return lines
    text = path.read_text(encoding="utf-8")
    lines.append(f"kernel.sha256={sha256_file(path)}")
    lines.append(f"kernel.bare_asserts={bare_assert_count(path)}")
    tree = ast.parse(text)
    names = [node.name for node in ast.walk(tree) if isinstance(node, ast.FunctionDef)]
    lines.append(f"kernel.quantize_e4m3_defs={names.count('quantize_e4m3')}")
    found = {}
    for node in tree.body:
        if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
            if node.target.id in schedules and node.value is not None:
                raw = ast.literal_eval(node.value)
                found[node.target.id] = tuple(tuple(Fraction(v) for v in step) for step in raw)
    match = all(found.get(name) == schedules[name] for name in schedules)
    lines.append(f"kernel.coefficients_match_mb_schedules={1 if match else 0}")
    lines.append(f"kernel.claims_n_max_2_to_23={1 if 'lengths[\"N_max\"] == 1 << 23' in text else 0}")
    lines.append(f"kernel.mentions_975e-4={1 if '9.75' in text else 0}")
    lines.append(f"kernel.split_flags_not_simulated={1 if 'split_flags' in text and 'not simulated' in text else 0}")
    lines.append(f"kernel.gpu_not_claimed={1 if 'wall_clock_claimed' in text and 'Speedup is not claimed' in text else 0}")
    lines.append(f"kernel.uses_fraction={1 if 'Fraction' in text else 0}")
    return lines


def audit_rational(schedules) -> list[str]:
    path = ROOT / "cert" / "exact_ns_interval_cert.py"
    if not path.is_file():
        return ["rational.present=0", "rational.sha256=MISSING"]
    text = path.read_text(encoding="utf-8")
    tree = ast.parse(text)
    decimals = {}
    for node in tree.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            name = node.targets[0].id
            if name in ("_CERT6_DEC", "_CERT7_DEC", "_CERT8_DEC"):
                decimals[name] = ast.literal_eval(node.value)
    mapping = {
        "_CERT6_DEC": "CERT6_ROBUST",
        "_CERT7_DEC": "CERT7_ROBUST",
        "_CERT8_DEC": "CERT8_ROBUST",
    }
    matched = 1
    for src, dest in mapping.items():
        rows = decimals.get(src)
        if rows is None or len(rows) != len(schedules[dest]):
            matched = 0
            break
        for got, expect in zip(rows, schedules[dest]):
            # Python's decimal-to-binary64 rounding of the copied literals.
            dyadic = tuple(Fraction(float(piece)) for piece in got)
            if dyadic != expect:
                matched = 0
                break
    # 1.0125 is not the dyadic of 81/80. The rational cert documents 81/80.
    margin_gap = Fraction(float("1.0125")) - Fraction(81, 80)
    return [
        "rational.present=1",
        f"rational.sha256={sha256_file(path)}",
        f"rational.bare_asserts={bare_assert_count(path)}",
        f"rational.uses_fraction={1 if 'Fraction' in text else 0}",
        f"rational.mentions_975e-4={1 if '9.75' in text else 0}",
        f"rational.decimals_match_mb_schedules={matched}",
        f"rational.states_975_below_sharp={1 if 'strictly below the sharp bound' in text else 0}",
        f"rational.margin_literal_is_81_80={1 if '1.0125 = 81/80' in text else 0}",
        f"float_1_0125_minus_81_80={margin_gap}",
        f"rational.preset_k=CERT6:3,CERT7:7,CERT8:8"
        if '("CERT6_ROBUST", CERT6_ROBUST, 3)' in text
        and '("CERT7_ROBUST", CERT7_ROBUST, 7)' in text
        and '("CERT8_ROBUST", CERT8_ROBUST, 8)' in text
        else "rational.preset_k=MISMATCH",
    ]


def audit_lean() -> list[str]:
    path = ROOT / "lean_mb" / "MockingbirdCert.lean"
    if not path.is_file():
        return [
            "lean.present=0",
            "lean.sha256=MISSING",
            "lean.theorems=0",
            "lean.sorry=0",
            "lean.axiom=0",
            "lean.native_decide=0",
            "lean.import_init_only=0",
            "lean.concrete_stubs=0",
        ]
    text = path.read_text(encoding="utf-8")
    imports = [line.strip() for line in text.splitlines() if line.strip().startswith("import ")]
    init_only = imports == ["import Init"]
    theorems = []
    stubs = 0
    for line in text.splitlines():
        stripped = line.strip()
        if stripped.startswith("theorem "):
            theorems.append(stripped)
            head, _, _rest = stripped.partition(":=")
            if "∀" not in head and "(" not in head and "{" not in head:
                stubs += 1
    def count_word(word: str) -> int:
        return sum(1 for line in text.splitlines() if word in line.split("--")[0])
    return [
        "lean.present=1",
        f"lean.sha256={sha256_file(path)}",
        f"lean.theorems={len(theorems)}",
        f"lean.sorry={count_word('sorry')}",
        f"lean.axiom={count_word('axiom')}",
        f"lean.native_decide={count_word('native_decide')}",
        f"lean.import_init_only={1 if init_only else 0}",
        f"lean.concrete_stubs={stubs}",
        f"lean.imports={'|'.join(imports) if imports else 'NONE'}",
    ]


def pattern_rows(prepared) -> list[str]:
    n = len(prepared)
    rows = []
    zero = (Fraction(0),) * n
    image_lo, image_hi = image_under(prepared, BAND_LO, BAND_HI, zero)
    dev = max(abs(image_lo - 1), abs(image_hi - 1))
    rows.append(("clean_lo", image_lo, "clean_hi", image_hi, "clean_dev", dev))
    return rows


def main() -> None:
    need(bare_assert_count(Path(__file__)) == 0, "verifier contains a bare assert")
    prove_a2()
    norms = prove_int64()
    quant = prove_quantizers()
    schedules = load_schedules()
    ns16 = parse_ns16()
    sched_text = (NEON / "mb_schedules.py").read_text(encoding="utf-8")
    printed = {
        "CERT6_ROBUST": ("9.69e-4", "1.18e-3", "1.00097"),
        "CERT7_ROBUST": ("8.2e-6", "5.02e-4", "1.000008"),
        "CERT8_ROBUST": ("5.8e-12", "2.43e-4", "1.0000"),
    }
    for name, (band_s, lift_s, over_s) in printed.items():
        need(band_s in sched_text and lift_s in sched_text and over_s in sched_text, f"docstring missing {name}")

    lines = [
        "audit=mockingbird-u2-r4",
        "arithmetic=Fraction/int",
        f"fixed_point_bits={P}",
        f"a2_factorization=1",
        f"a2_cubic_envelope=5/2",
        f"plain_e4m3_unit={quant['plain']}",
        f"two_slice_unit={quant['split']}",
        f"two_slice_witness=529/1024",
        f"nine_75e_4_covers_two_slice=0",
        f"two_slice_below_bf16_half_ulp_on_unit=1",
        f"n_max_flat={norms['n_max_flat']}",
        f"n_max_shifted={norms['n_max_shifted']}",
        f"term_max={norms['term_max']}",
        f"ns16_norm_bits={ns16['NORM_BITS']}",
        f"ns16_resid_exp={ns16['RESID_EXP']}",
        f"ns16_ortho_margin_dyadic={ns16['ORTHO_MARGIN']}",
        f"margin_decimal_81_80_gap={ns16['ORTHO_MARGIN'] - Fraction(81, 80)}",
        f"class_window=102/100000",
        "s_figures_recomputed_from_ns16=0",
        "s_ge_3_3_impossible_as_multiple_of_two_slice_inside_class_window=1",
    ]
    # 3.3 * 2^{-10} = 33/10240 > 102/100000, so no schedule can absorb 3.3
    # copies of the attained 2-slice error inside a ±1.02e-3 window.
    need(Fraction(33, 10) * Fraction(1, 1024) > WINDOW, "3.3 x 2^{-10} should exit the window")
    lines.append(f"multiple_3_3_times_2_slice={Fraction(33, 10) / 1024}")

    hold: list[str] = []
    for name, steps in schedules.items():
        prepared = prep_schedule(steps)
        clean_lo, clean_hi = image_under(prepared, BAND_LO, BAND_HI, (Fraction(0),) * len(steps))
        dev = max(abs(clean_lo - 1), abs(clean_hi - 1))
        band_s, lift_s, over_s = printed[name]
        band_ok = matches_printed(dev, band_s)
        over_ok = matches_printed(clean_hi, over_s)
        edge_lo, edge_hi = lift_edge(prepared)
        # The crossing enclosure is [edge_lo, edge_hi]; the printed edge is a measurement.
        lift_ok = matches_printed(edge_hi, lift_s) or matches_printed(edge_lo, lift_s)
        rho_ok, rho_bad = rho_bounds(prepared)
        gain0 = derivative_at_zero(steps)
        lines.append(f"{name}.steps={len(steps)}")
        lines.append(f"{name}.band_lo={clean_lo}")
        lines.append(f"{name}.band_hi={clean_hi}")
        lines.append(f"{name}.band_dev={dev}")
        lines.append(f"{name}.band_matches_docstring={1 if band_ok else 0}")
        lines.append(f"{name}.overshoot_matches_docstring={1 if over_ok else 0}")
        lines.append(f"{name}.lift_lo={edge_lo}")
        lines.append(f"{name}.lift_hi={edge_hi}")
        lines.append(f"{name}.lift_matches_docstring={1 if lift_ok else 0}")
        lines.append(f"{name}.rho_inside={rho_ok}")
        lines.append(f"{name}.rho_outside={rho_bad}")
        lines.append(f"{name}.derivative_at_0={gain0}")
        lines.append(f"{name}.class_window_unperturbed={1 if inside_window(clean_lo, clean_hi) else 0}")
        if not band_ok:
            hold.append(f"{name}-band-docstring")
        if not over_ok:
            hold.append(f"{name}-overshoot-docstring")
        if not lift_ok:
            hold.append(f"{name}-lift-docstring")
        # Full split at the attained 2-slice radius, and plain E4M3 on any proper tail.
        full_split = image_under(prepared, BAND_LO, BAND_HI, (Fraction(1, 1024),) * len(steps))
        lines.append(f"{name}.full_two_slice_inside={1 if inside_window(*full_split) else 0}")
        for k in range(0, len(steps) + 1):
            radii = (Fraction(1, 1024),) * k + (Fraction(1, 32),) * (len(steps) - k)
            image = image_under(prepared, BAND_LO, BAND_HI, radii)
            lines.append(f"{name}.tail_plain_k={k}:inside={1 if inside_window(*image) else 0}")
        # Kernel store model on the unit interval only: fp16+E4M3 is 2^{-16}, fp16 alone is 2^{-12}.
        for k in range(0, len(steps) + 1):
            radii = (Fraction(1, 1 << 16),) * k + (Fraction(1, 1 << 12),) * (len(steps) - k)
            image = image_under(prepared, BAND_LO, BAND_HI, radii)
            lines.append(f"{name}.tail_fp16_k={k}:inside={1 if inside_window(*image) else 0}")
        last = steps[-1]
        lines.append(
            f"{name}.last_minus_a2="
            f"{last[0] - A2[0]}|{last[1] - A2[1]}|{last[2] - A2[2]}"
        )

    lines.extend(audit_kernel(schedules))
    lines.extend(audit_rational(schedules))
    lines.extend(audit_lean())
    if "kernel.present=0" in lines:
        hold.append("kernel-missing")
    if "kernel.coefficients_match_mb_schedules=0" in lines:
        hold.append("kernel-coefficients")
    if "rational.present=0" in lines:
        hold.append("rational-missing")
    if "rational.decimals_match_mb_schedules=0" in lines:
        hold.append("rational-decimals")
    if "lean.present=0" in lines:
        hold.append("lean-missing")
    for key in (
        "lean.sorry=0",
        "lean.axiom=0",
        "lean.native_decide=0",
        "lean.import_init_only=1",
        "lean.concrete_stubs=0",
    ):
        if "lean.present=1" in lines and key not in lines:
            # present file that fails a static gate
            short = key.split(".")[1].split("=")[0]
            if not any(item.startswith(f"lean.{short}=") and item == key for item in lines):
                hold.append(f"lean-{short}")
    if "lean.present=1" in lines:
        if "lean.sorry=0" not in lines:
            hold.append("lean-sorry")
        if "lean.axiom=0" not in lines:
            hold.append("lean-axiom")
        if "lean.native_decide=0" not in lines:
            hold.append("lean-native_decide")
        if "lean.import_init_only=1" not in lines:
            hold.append("lean-import")
        if "lean.concrete_stubs=0" not in lines:
            hold.append("lean-stubs")
        theorem_line = next(item for item in lines if item.startswith("lean.theorems="))
        if theorem_line.endswith("=0"):
            hold.append("lean-no-theorems")
    lines.append("split_flags_source=certificate assumes every step; fewer steps are measured only; CERT6 preset k=3 is a measurement")
    lines.append("model_u2=additive scalar radii against the printed +/-1.02e-3 window; not the vendor s")
    verdict = "HOLD" if hold else "READY_FOR_PR"
    lines.append(f"verdict={verdict}")
    lines.append(f"hold={','.join(hold) if hold else 'none'}")
    lines.append(f"verifier_sha256={sha256_file(Path(__file__))}")
    lines.append(f"mb_schedules_sha256={sha256_file(NEON / 'mb_schedules.py')}")
    lines.append(f"mb_ns16_schedule_sha256={sha256_file(NEON / 'mb_ns16_schedule.py')}")
    body = "\n".join(sorted(lines)) + "\n"
    digest = sha256_bytes(body.encode("utf-8"))
    print(f"R4-RECEIPT-SHA256={digest}")
    print(body, end="")


if __name__ == "__main__":
    main()
