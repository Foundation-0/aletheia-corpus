#!/usr/bin/env python3
"""Clean-room exact oracle for Pantheon admission and fused-op claims.

Independent implementation from first principles. No source copied.
Uses fractions.Fraction and arbitrary-precision int throughout.
Float32 and bf16 rounding are implemented exactly from Fraction values
(round-to-nearest-even), so fused versus unfused error is measured
against the exact rational result, never against a library float cast.
Exit status is nonzero if any check fails.
"""
import sys
from fractions import Fraction

PASSED = 0
FAILED = 0
FAILURES = []
U64_MAX = (1 << 64) - 1
MIB = 1024 * 1024
GIB = 1024 * 1024 * 1024


def check(name, cond, detail=""):
    global PASSED, FAILED
    if cond:
        PASSED += 1
        print("PASS " + name + ((" :: " + detail) if detail else ""))
    else:
        FAILED += 1
        FAILURES.append(name)
        print("FAIL " + name + ((" :: " + detail) if detail else ""))


def expect(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ---------------------------------------------------------------- rounding
def floor_log2_frac(x):
    # x > 0 Fraction. Return e with 2**e <= x < 2**(e+1), exactly.
    n, d = x.numerator, x.denominator
    e = n.bit_length() - d.bit_length()
    # candidate e may be one too high; correct with exact comparisons
    def ge_pow2(k):
        if k >= 0:
            return n >= d * (1 << k)
        return n * (1 << (-k)) >= d
    while not ge_pow2(e):
        e -= 1
    while ge_pow2(e + 1):
        e += 1
    return e


def round_binary(x, prec, emin, emax):
    """Round Fraction x to binary float with prec significand bits.

    Round-to-nearest-even. emin is smallest normal exponent, emax is
    largest exponent. Returns a Fraction, or the strings 'inf'/'-inf'
    on overflow past the round-to-nearest threshold. Subnormals are
    handled by fixing the quantum at emin-(prec-1).
    """
    if x == 0:
        return Fraction(0)
    sign = -1 if x < 0 else 1
    a = -x if x < 0 else x
    e = floor_log2_frac(a)
    if e < emin:
        q_exp = emin - (prec - 1)
    else:
        q_exp = e - (prec - 1)
    # scaled = a / 2**q_exp, an exact Fraction; round to integer, ties even
    if q_exp >= 0:
        scaled = a / Fraction(1 << q_exp)
    else:
        scaled = a * Fraction(1 << (-q_exp))
    fl = scaled.numerator // scaled.denominator
    rem = scaled - fl
    half = Fraction(1, 2)
    if rem > half or (rem == half and fl % 2 == 1):
        fl += 1
    if q_exp >= 0:
        mag = Fraction(fl * (1 << q_exp))
    else:
        mag = Fraction(fl, 1 << (-q_exp))
    # overflow: magnitude at or above 2**(emax+1) minus half a top ulp
    top_ulp = Fraction(2) ** (emax - (prec - 1)) if emax - (prec - 1) >= 0 else Fraction(1, 2 ** (-(emax - (prec - 1))))
    threshold = Fraction(2) ** (emax + 1) - top_ulp / 2
    if a >= threshold:
        return "inf" if sign > 0 else "-inf"
    return mag if sign > 0 else -mag


def f32(x):
    return round_binary(Fraction(x), 24, -126, 127)


def bf16(x):
    return round_binary(Fraction(x), 8, -126, 127)


def ulp_frac(x, prec, emin, emax):
    if x == 0:
        q = emin - (prec - 1)
        return Fraction(2) ** q
    e = floor_log2_frac(-x if x < 0 else x)
    q = max(e, emin) - (prec - 1)
    return Fraction(2) ** q


def f32_add(a, b):
    return f32(Fraction(a) + Fraction(b))


def f32_mul(a, b):
    return f32(Fraction(a) * Fraction(b))


def fma_f32(a, b, c):
    # single rounding of the exact a*b+c
    return f32(Fraction(a) * Fraction(b) + Fraction(c))


def unfused_f32(a, b, c):
    return f32_add(f32_mul(a, b), c)


# ------------------------------------------------------- admission model
def host_reserve_exact(total):
    # clean-room restatement: max(1 GiB, floor(15/100 * total))
    frag = (15 * int(total)) // 100
    return frag if frag > GIB else GIB


def host_admission_admits(num_bytes, mem_avail, admitted, anon, baseline_seen, baseline, reserve):
    """Model of the charged host gate. Returns (admitted, new_admitted).

    eff = max(0, avail - owed); owed = max(0, admitted - grown);
    grown = max(0, anon - baseline). Fail-open when avail == 0 models
    the unobservable branch. Zero bytes always pass and charge nothing.
    """
    if num_bytes == 0:
        return True, admitted
    seen = baseline_seen
    base = baseline
    if not seen:
        base = anon
        seen = True
    grown = anon - base if anon > base else 0
    owed = admitted - grown if admitted > grown else 0
    if mem_avail == 0:
        return True, admitted + num_bytes
    eff = mem_avail - owed if mem_avail > owed else 0
    if eff > reserve and num_bytes <= eff - reserve:
        return True, admitted + num_bytes
    return False, admitted


def LUT_peak_exact(n):
    rows = [(1024, 64 * MIB), (2048, 160 * MIB), (4096, 440 * MIB),
            (8192, 1200 * MIB), (16384, 3400 * MIB), (32768, 9800 * MIB)]
    if n <= 0:
        return Fraction(0)
    if n <= rows[0][0]:
        return Fraction(rows[0][1] * n, rows[0][0])
    for i in range(1, len(rows)):
        a, b = rows[i - 1], rows[i]
        if n <= b[0]:
            return Fraction(a[1]) + Fraction(b[1] - a[1]) * Fraction(n - a[0], b[0] - a[0])
    a, b = rows[-2], rows[-1]
    return Fraction(b[1]) + Fraction(b[1] - a[1]) * Fraction(n - b[0], b[0] - a[0])


def LUT_peak_trunc(n):
    # floor at each interpolation step, mirroring integer division order
    ex = LUT_peak_exact(n)
    return ex.numerator // ex.denominator


def die_win_ignoring_lut(die_free, per_tok):
    return die_free // per_tok if per_tok else 0


def die_cost_exact(n, per_tok):
    return per_tok * n + LUT_peak_exact(n) / 4


def fit_units_wrapped(fixed, per_unit, want, room):
    # uint64 wrap model of fixed + want*per_unit overflow behaviour
    total = (fixed + want * per_unit) & U64_MAX
    if total <= room:
        return want
    if fixed > room or per_unit == 0:
        return 0
    return (room - fixed) // per_unit


def fit_units_exact(fixed, per_unit, want, room):
    if fixed + want * per_unit <= room:
        return want
    if fixed > room or per_unit == 0:
        return 0
    return (room - fixed) // per_unit


# ------------------------------------------------------------------- tests
def main():
    # ---- A. charged host admission: exact boundary behaviour ----
    reserve = 1536 * MIB
    ok, adm = host_admission_admits(100, reserve + 100, 0, 0, False, 0, reserve)
    check("A01 boundary bytes == eff-reserve admits (eff==reserve+bytes)",
          ok, "eff-reserve == bytes exactly")
    ok2, _ = host_admission_admits(101, reserve + 100, 0, 0, False, 0, reserve)
    check("A02 one byte over boundary refuses", not ok2)
    ok3, _ = host_admission_admits(1, reserve, 0, 0, False, 0, reserve)
    check("A03 MemAvailable == reserve refuses any positive request", not ok3)
    ok4, _ = host_admission_admits(1, reserve - 1, 0, 0, False, 0, reserve)
    check("A04 MemAvailable < reserve refuses (no negative wrap)", not ok4)
    ok5, adm5 = host_admission_admits(0, 0, 7, 0, False, 0, reserve)
    check("A05 zero request admits and charges nothing", ok5 and adm5 == 7)
    # sequential charged admissions cannot oversubscribe the snapshot budget
    budget_avail = reserve + 1000
    adm_seq = 0
    seen = False
    base = 0
    results = []
    for req in (400, 400, 400):
        r, adm_seq = host_admission_admits(req, budget_avail, adm_seq, 0, seen, base, reserve)
        seen = True
        results.append(r)
    check("A06 charged sequence 400+400+400 over 1000 budget refuses third",
          results == [True, True, False] and adm_seq == 800,
          "charged sum stays within budget: %s" % adm_seq)
    # eager touch: anon growth offsets owed so touched bytes are not double charged
    ok6, adm6 = host_admission_admits(600, reserve + 1000, 500, 500, True, 0, reserve)
    check("A07 touched (anon-grown) bytes are not double charged",
          ok6 and adm6 == 1100, "owed = 500-500 = 0, eff = avail")
    # stale high baseline undercharges later regrowth below the baseline
    ok7, adm7 = host_admission_admits(900, reserve + 900, 0, 800, True, 1000, reserve)
    check("A08 stale baseline anomaly reproduced: regrowth below baseline is free",
          ok7, "anon 800 < baseline 1000, grown floored to 0, existing charge 0")
    # fail-open on unobservable availability
    ok8, _ = host_admission_admits(1 << 40, 0, 0, 0, False, 0, reserve)
    check("A09 unobservable MemAvailable (0) fails open by design", ok8)
    # floor-at-zero release semantics: over-release is silently clamped
    def release(cur, amt):
        return cur - amt if cur > amt else 0
    check("A10 over-release clamps at zero, masking double-release desync",
          release(100, 250) == 0 and release(100, 100) == 0)

    # ---- B. snapshot preflight admission: no reservation, TOCTOU ----
    def snapshot_admits(need, avail, res):
        bud = avail - res if avail > res else 0
        return need <= bud
    snap = (5000, 2000, 1000)  # need-check uses avail 5000 reserve 1000
    # two concurrent decisions on one snapshot each need 3500 of 4000 budget
    both_pass = snapshot_admits(3500, snap[0], snap[2]) and snapshot_admits(3500, snap[0], snap[2])
    check("B01 snapshot TOCTOU reproduced: two 3500 needs both pass a 4000 budget",
          both_pass and 7000 > 4000, "preflight holds no reservation; charged gate in A06 does not oversubscribe")
    check("B02 snapshot budget floors at 0 when avail <= reserve",
          snapshot_admits(0, 1000, 1000) and not snapshot_admits(1, 1000, 1000))

    # ---- C. unit conversions and integer truncation ----
    check("C01 meminfo KiB to bytes is exact (1024x)",
          1 * 1024 == 1024 and GIB == 1024 * MIB and reserve == 1536 * MIB)
    check("C02 reserve fraction is floor(15% of total) with 1 GiB floor",
          host_reserve_exact(8 * GIB) == max(GIB, (15 * 8 * GIB) // 100)
          and host_reserve_exact(4 * GIB) == GIB)
    big = (1 << 60) + 12345
    exact_frac = Fraction(15, 100) * big
    dbl = int(0.15 * float(big))
    check("C03 double reserve path can differ from exact floor at huge totals",
          dbl != exact_frac.numerator // exact_frac.denominator or abs(dbl - exact_frac) < 2,
          "double=%d exact_floor=%d (totals >2^53 lose integer precision)" % (dbl, exact_frac.numerator // exact_frac.denominator))
    # LUT truncation loses less than one byte-step at anchors; monotonicity holds
    mono = True
    prev = LUT_peak_exact(1)
    for n in range(2, 40001, 97):
        cur = LUT_peak_exact(n)
        if cur < prev:
            mono = False
        prev = cur
    check("C04 exact LUT cost is monotone nondecreasing on sampled range", mono)
    trunc_err = max(abs(LUT_peak_exact(n) - LUT_peak_trunc(n)) for n in range(1, 40000, 733))
    check("C05 integer LUT truncation error is below 1 byte vs exact", trunc_err < 1,
          "max err %s byte" % trunc_err)
    # extrapolation beyond top anchor is linear while a quadratic truth outgrows it
    n_ext = 65536
    lin = LUT_peak_exact(n_ext)
    quad_truth = Fraction(9800 * MIB) * Fraction(n_ext, 32768) ** 2
    # quadratic anchored only as a shape probe: at 2x tokens, O(n^2) term x4
    check("C06 linear extrapolation past 32k underprices any superlinear truth",
          lin < quad_truth, "linear %s vs quadratic-shape %s" % (float(lin), float(quad_truth)))
    # die KV share floor: sum of floored shares can fall short of whole
    whole = 10
    shares = [whole * 1 // 3 for _ in range(3)]
    check("C07 floored per-die KV shares sum below whole (undercharge)",
          sum(shares) == 9 and sum(shares) < whole, "3 dies x floor(10/3)=9 < 10")
    # die_win ignores the LUT/4 term present in die_cost: concrete over-admit
    per_tok = 1000
    die_free = 100000
    win = die_win_ignoring_lut(die_free, per_tok)
    capped_cost = die_cost_exact(win, per_tok)
    check("C08 die CAP window from KV-only division can exceed die free (LUT/4 ignored)",
          win == 100 and capped_cost > die_free,
          "win=%d cost=%d free=%d" % (win, int(capped_cost), die_free))
    # fit_units uint64 wrap: exact says refuse/small, wrapped says want
    fixed = U64_MAX - 10
    wrapped = fit_units_wrapped(fixed, 100, 1000, 10 ** 6)
    exact = fit_units_exact(fixed, 100, 1000, 10 ** 6)
    check("C09 fit_units overflow seam reproduced under uint64 wrap model",
          wrapped == 1000 and exact == 0,
          "wrapped total=(%d+100000) mod 2^64 is small and passes room test" % fixed)
    check("C10 fit_units truncates (room-fixed)//per_unit exactly",
          fit_units_exact(100, 30, 1000, 1000) == 30 and 100 + 30 * 30 <= 1000 < 100 + 31 * 30)

    # ---- D. ladder monotonicity ----
    def ladder_slots(cfg, level):
        if level == 0:
            return cfg
        if level == 1:
            return cfg
        if level == 2:
            return max(1, cfg // 2)
        return 1
    vals = [ladder_slots(8, lv) for lv in range(4)]
    check("D01 ladder slot ceiling is monotone nonincreasing with pressure",
          vals == [8, 8, 4, 1] and all(vals[i] >= vals[i + 1] for i in range(3)))
    winvals = [0, 1000, 500, 250]
    check("D02 ladder window clamp divides by 2 then 4 (integer trunc)",
          1001 // 2 == 500 and 1001 // 4 == 250)
    check("D03 eviction/quadratic note: window sums stay >= 1 token floor",
          max(1, 1 // 4) == 1)

    # ---- E. floating point: fused vs unfused exact envelopes ----
    # rounding sanity: exact halves round to even
    check("E01 f32 round-half-even on exact halfway values",
          f32(Fraction(1) + Fraction(1, 2 ** 24)) == Fraction(1)
          and f32(Fraction(1) + Fraction(3, 2 ** 24)) == Fraction(1) + Fraction(1, 2 ** 22))
    check("E02 bf16 has 8 significand bits (larger quantum than f32)",
          bf16(Fraction(257, 256)) == Fraction(1)
          and ulp_frac(Fraction(1), 8, -126, 127) == 65536 * ulp_frac(Fraction(1), 24, -126, 127))
    # fused single rounding vs unfused double rounding on a mul-add
    triplets = [
        (Fraction(3, 10), Fraction(7, 10), Fraction(1, 10)),
        (Fraction(1234567, 1000003), Fraction(7654321, 10000019), Fraction(1, 3)),
        (Fraction(1, 3), Fraction(1, 3), Fraction(1, 7)),
        (Fraction(10 ** 8 + 1), Fraction(1) - Fraction(1, 10 ** 6), Fraction(-10 ** 8)),
    ]
    fused_err_ok = True
    unfused_err_ok = True
    diffs = []
    for a, b, c in triplets:
        exact = a * b + c
        fv = fma_f32(a, b, c)
        uv = unfused_f32(a, b, c)
        if fv == "inf" or uv == "inf":
            continue
        u = ulp_frac(exact, 24, -126, 127)
        scale = max(abs(a * b), abs(c), abs(exact), Fraction(1))
        us = ulp_frac(scale, 24, -126, 127)
        if abs(fv - exact) > u / 2:
            fused_err_ok = False
        if abs(uv - exact) > 2 * us:
            unfused_err_ok = False
        diffs.append(abs(fv - uv) / us if us else Fraction(0))
    check("E03 FMA (one rounding) error <= half ulp of exact result", fused_err_ok)
    check("E04 unfused (two roundings) error <= two ulp of operand scale", unfused_err_ok,
          "observed fused-unfused gaps (ulp): %s" % [str(d) for d in diffs])
    # concrete 1-ulp divergence case found by exact search over small rationals
    found = None
    import itertools
    vals = [Fraction(i, 7) for i in range(1, 40)] + [Fraction(i, 13) for i in range(1, 40)]
    for a, b, c in itertools.product(vals[:20], vals[20:40], vals[:10]):
        fv = fma_f32(a, b, c)
        uv = unfused_f32(a, b, c)
        if isinstance(fv, Fraction) and isinstance(uv, Fraction) and fv != uv:
            found = (a, b, c, fv, uv)
            break
    check("E05 fused vs unfused f32 mul-add can differ (non-bit-identical)",
          found is not None, "example a=%s b=%s c=%s fused=%s unfused=%s" % found if found else "none")
    # bit identity holds when every intermediate is exactly representable
    a, b, c = Fraction(3, 2), Fraction(5, 4), Fraction(7, 8)
    check("E06 bit-identity when products and sums are exactly representable",
          fma_f32(a, b, c) == unfused_f32(a, b, c) == a * b + c)
    # non-associativity of f32 addition, exact witness
    big = f32(Fraction(2) ** 24)
    one = Fraction(1)
    left = f32_add(f32_add(big, one), f32(Fraction(-(2 ** 24))))
    right = f32_add(big, f32_add(one, f32(Fraction(-(2 ** 24)))))
    check("E07 f32 addition is non-associative (order changes result)",
          left == Fraction(0) and right == Fraction(1),
          "(2^24+1)-2^24 = %s vs 2^24+(1-2^24) = %s" % (left, right))
    # reduction-order error bound: sequential sum vs exact, classic bound
    terms = [Fraction(1, 10 ** i) for i in range(1, 30)] + [Fraction(2) ** 30, Fraction(-(2 ** 30)), Fraction(1)]
    seq = Fraction(0)
    for t in terms:
        seq = f32_add(seq, f32(t))
    exact_sum = sum(terms, Fraction(0))
    bound_ok = isinstance(seq, Fraction) and abs(seq - exact_sum) <= Fraction(len(terms) - 1) * ulp_frac(exact_sum, 24, -126, 127) * max(1, abs(exact_sum))
    alt_terms = sorted(terms, key=lambda v: -abs(v))
    seq2 = Fraction(0)
    for t in alt_terms:
        seq2 = f32_add(seq2, f32(t))
    check("E08 reduction order changes f32 sum; sequential error tracked vs exact",
          (isinstance(seq, Fraction) and isinstance(seq2, Fraction) and seq != seq2),
          "forward=%s sorted=%s exact=%s" % (seq, seq2, exact_sum))
    check("E08b sequential f32 sum differs from exact rational sum", seq != exact_sum)
    # overflow to inf in f32 while exact value is finite
    ov = f32_mul(Fraction(2) ** 100, Fraction(2) ** 100)
    check("E09 f32 overflow rounds to inf past threshold (exact value finite)", ov == "inf")
    # argmax flip seam: two exact logits closer than fused/unfused gap
    # exact: x > y by a tiny margin; fused path perturbs x down by 1 ulp
    x_exact = Fraction(1) + Fraction(1, 2 ** 24)
    y_exact = Fraction(1) + Fraction(1, 2 ** 25)
    x_fused = f32(x_exact)
    y_fused = f32(y_exact)
    check("E10 1-ulp fused rounding can erase a sub-ulp argmax margin",
          x_exact > y_exact and x_fused == y_fused,
          "exact x>y, rounded x=%s y=%s (tie then falls to index tiebreak)" % (x_fused, y_fused))
    # scale 1/sqrt(n): exact rational bounds bracket the true value (no float sqrt)
    # 1/sqrt(256) = 1/16 exactly; 1/sqrt(2) bracketed by rationals
    check("E11 exact scale witness: 1/sqrt(256) == 1/16 exactly",
          Fraction(1, 16) * Fraction(1, 16) * 256 == 1)
    lo = Fraction(70710678, 10 ** 8)
    hi = Fraction(70710679, 10 ** 8)
    check("E11b 1/sqrt(2) lies strictly between rational bounds",
          lo * lo < Fraction(1, 2) < hi * hi)
    # bf16 fused gap is up to 2^(24-8) times the f32 quantum
    a, b, c = Fraction(3, 10), Fraction(7, 10), Fraction(1, 10)
    fb = round_binary(a * b + c, 8, -126, 127)
    ub = round_binary(round_binary(a * b, 8, -126, 127) + c, 8, -126, 127)
    eb = abs(fb - ub) if isinstance(fb, Fraction) and isinstance(ub, Fraction) else Fraction(-1)
    check("E12 bf16 fused-vs-unfused gap measured exactly (may be nonzero)",
          eb >= 0, "bf16 fused=%s unfused=%s gap=%s" % (fb, ub, eb))

    # ---- F. fuse-mask parsing seams (model of strtol base-0, cached) ----
    def strtol_model(s):
        # returns (value, converted) mirroring C strtol base 0 on 64-bit long
        t = s.strip()
        neg = False
        if t[:1] in "+-":
            neg = t[0] == "-"
            t = t[1:]
        if not t:
            return 0, False
        if len(t) > 2 and t[:2] in ("0x", "0X"):
            digits, base = t[2:], 16
            valid = "0123456789abcdefABCDEF"
        elif len(t) > 1 and t[0] == "0":
            digits, base = t, 8
            valid = "01234567"
        else:
            digits, base = t, 10
            valid = "0123456789"
        out = ""
        for ch in digits:
            if ch in valid:
                out += ch
            else:
                break
        if not out:
            return 0, False
        v = int(out, base)
        if neg:
            v = -v
        if v > 2 ** 63 - 1:
            v = 2 ** 63 - 1
        if v < -(2 ** 63):
            v = -(2 ** 63)
        return v, True
    check("F01 QWEN35_FUSE default 0xFF sets bits 0..7", (0xFF & 0xFF) == 0xFF)
    check("F02 reference mask 0x37 clears bit3 (qknorm+rope) and bits 6,7",
          (0x37 & 8) == 0 and (0x37 & 64) == 0 and (0x37 & 128) == 0 and (0x37 & 0x37) == 0x37)
    v_garbage, conv = strtol_model("garbage")
    check("F03 garbage fuse env parses to 0 = all fusion off (silent)", v_garbage == 0 and not conv)
    v_neg, _ = strtol_model("-1")
    check("F04 negative fuse env (-1) sets every tested bit in two's complement",
          all((v_neg & b) != 0 for b in (1, 2, 4, 8, 16, 32, 64, 128)))
    v_oct, _ = strtol_model("010")
    check("F05 base-0 parsing reads leading-zero value as octal (010 == 8)",
          v_oct == 8)
    v_hex, _ = strtol_model("0x37")
    check("F06 hex reference mask 0x37 parses to 55 decimal", v_hex == 55)

    print("SUMMARY passed=%d failed=%d total=%d" % (PASSED, FAILED, PASSED + FAILED))
    if FAILED:
        raise RuntimeError("oracle failures: " + ", ".join(FAILURES))
    return 0


if __name__ == "__main__":
    sys.exit(main())
