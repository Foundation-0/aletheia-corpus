#!/usr/bin/env python3
"""SCALE at the sharp [2, 4] two-slice cap. Fraction and int only.

The unit-interval certificate uses ε_q = 1/1024. On [2, 4] the same two-slice
map has absolute error 1/256. This script recomputes the safety factor with
that radius, and again with the cap of each step's own image.
"""

from __future__ import annotations

import hashlib
from fractions import Fraction
import importlib.util

spec = importlib.util.spec_from_file_location(
    "ns", "cert/exact_ns_interval_cert.py"
)
ns = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ns)


def round_ties_even(num: int, den: int) -> int:
    q, r = divmod(num, den)
    twice = r * 2
    if twice < den or (twice == den and q % 2 == 0):
        return q
    return q + 1


def q1(x: Fraction) -> Fraction:
    """E4M3FN round-to-nearest, ties to even, saturate at 448."""
    if x < 0:
        return -q1(-x)
    if x == 0:
        return Fraction(0)
    if x >= 448:
        return Fraction(448)
    if x <= Fraction(1, 64):
        mant = round_ties_even(x.numerator * 512, x.denominator)
        if mant >= 8:
            return Fraction(1, 64)
        return Fraction(mant, 512)
    e = ns.floor_log2(x)
    unit_shift = e - 3
    if unit_shift >= 0:
        scaled_n = x.numerator
        scaled_d = x.denominator << unit_shift
    else:
        scaled_n = x.numerator << -unit_shift
        scaled_d = x.denominator
    mant = round_ties_even(scaled_n, scaled_d)
    if mant == 16:
        e += 1
        mant = 8
        unit_shift = e - 3
    if unit_shift >= 0:
        val = Fraction(mant << unit_shift, 1)
    else:
        val = Fraction(mant, 1 << -unit_shift)
    if val > 448:
        return Fraction(448)
    return val


def q2(x: Fraction) -> Fraction:
    primary = q1(x)
    return primary + q1((x - primary) * 64) / 64


# (right edge, split cap, plain cap) on (edge/2, edge].
EDGES = (
    (Fraction(1, 2), Fraction(1, 2048), Fraction(1, 64)),
    (Fraction(1), Fraction(1, 1024), Fraction(1, 32)),
    (Fraction(2), Fraction(1, 512), Fraction(1, 16)),
    (Fraction(4), Fraction(1, 256), Fraction(1, 8)),
    (Fraction(8), Fraction(1, 128), Fraction(1, 4)),
)


def caps_for(mag: Fraction, split: bool) -> Fraction | None:
    for edge, spl, plain in EDGES:
        if mag <= edge:
            return spl if split else plain
    return None


def prove_caps() -> None:
    codes = ns.e4m3_codepoints()
    plain = (
        (Fraction(1, 2), Fraction(1), Fraction(1, 32)),
        (Fraction(1), Fraction(2), Fraction(1, 16)),
        (Fraction(2), Fraction(4), Fraction(1, 8)),
        (Fraction(4), Fraction(8), Fraction(1, 4)),
        (Fraction(0), Fraction(2), Fraction(1, 16)),
        (Fraction(0), Fraction(4), Fraction(1, 8)),
        (Fraction(0), Fraction(8), Fraction(1, 4)),
    )
    for lo, hi, expect in plain:
        got = ns.max_rn_error(codes, lo, hi)
        ns.check(got == expect, f"plain cap [{lo}, {hi}] = {got}")
    # Primary half-gap G implies |y| <= 64 G, and q1 on that window
    # has error H, so the two-slice error is at most H/64.
    slices = (
        (Fraction(1, 32), Fraction(2), Fraction(1, 1024)),
        (Fraction(1, 16), Fraction(4), Fraction(1, 512)),
        (Fraction(1, 8), Fraction(8), Fraction(1, 256)),
        (Fraction(1, 4), Fraction(16), Fraction(1, 128)),
    )
    for primary, window, cap in slices:
        ns.check(64 * primary == window, "residual window")
        resid = ns.max_rn_error(codes, Fraction(0), window)
        ns.check(resid / 64 == cap, f"slice cap {cap}")
    witnesses = (
        (Fraction(529, 1024), Fraction(1, 2), Fraction(33, 64), Fraction(1, 1024)),
        (Fraction(529, 512), Fraction(1), Fraction(33, 32), Fraction(1, 512)),
        (Fraction(529, 256), Fraction(2), Fraction(33, 16), Fraction(1, 256)),
        (Fraction(529, 128), Fraction(4), Fraction(33, 8), Fraction(1, 128)),
    )
    for x, primary, secondary, err in witnesses:
        ns.check(q1(x) == primary, f"q1 {x}")
        ns.check(q2(x) == secondary, f"q2 {x}")
        ns.check(abs(x - q2(x)) == err, f"err {x}")
    for k in range(8):
        x = Fraction(2) + Fraction(k, 4) + Fraction(17, 256)
        ns.check(abs(x - q2(x)) == Fraction(1, 256), f"cell {k}")


def pre_post(steps, crit_table, eps):
    img = (Fraction(0), ns.U_MAX)
    pres = []
    posts = []
    for t, ((a, b, c), crits) in enumerate(zip(steps, crit_table)):
        img = ns.range_p(a, b, c, img[0], img[1], crits)
        pres.append(img)
        e = eps[t]
        img = ns.snap_out(img[0] - e, img[1] + e)
        posts.append(img)
    return tuple(pres), tuple(posts)


def aware_eps(steps, crit_table, k_split, m, scale):
    inflate = ns.gamma_factor(m)
    n = len(steps)
    caps = [
        Fraction(1, 2048) if t < k_split else Fraction(1, 64) for t in range(n)
    ]
    for _ in range(12):
        eps = tuple(scale * c * inflate for c in caps)
        pres, posts = pre_post(steps, crit_table, eps)
        nxt = []
        for t, pre in enumerate(pres):
            mag = max(abs(pre[0]), abs(pre[1]))
            cap = caps_for(mag, t < k_split)
            if cap is None:
                return None
            nxt.append(cap)
        if nxt == caps:
            return tuple(caps), pres, posts
        caps = nxt
    raise AssertionError("cap iteration did not close")


def meets_scale(posts, peaks) -> bool:
    for img, cap in zip(posts, peaks):
        if max(abs(img[0]), abs(img[1])) > ns.SCALE_MARGIN * cap:
            return False
    return True


def aware_bracket(steps, crit_table, peaks, k, m, bits=18):
    lo, hi = Fraction(0), Fraction(64)

    def ok(scale: Fraction) -> bool:
        got = aware_eps(steps, crit_table, k, m, scale)
        if got is None:
            return False
        return meets_scale(got[2], peaks)

    if ok(hi):
        closed = aware_eps(steps, crit_table, k, m, hi)
        return hi, hi, closed[0]
    for _ in range(bits):
        mid = (lo + hi) / 2
        if ok(mid):
            lo = mid
        else:
            hi = mid
    closed = aware_eps(steps, crit_table, k, m, lo)
    return lo, hi, closed[0]


def main() -> None:
    prove_caps()
    lines = [
        "PEAK-BINADE SCALE",
        "flat split ε_q=1/256  flat plain ε_q=1/8  on images inside [-4, 4]",
        "domain [0, 80/81]",
    ]
    canonical = ["peak-binade-v1"]
    saved_split, saved_plain = ns.EPS_SPLIT, ns.EPS_PLAIN
    ns.EPS_SPLIT = Fraction(1, 256)
    ns.EPS_PLAIN = Fraction(1, 8)
    try:
        for name, steps, preset in ns.SCHEDULES:
            crit_table = tuple(
                ns.critical_points(a, b, c)[1] for a, b, c in steps
            )
            raw = ns.compose(steps, crit_table, Fraction(0), ns.U_MAX)
            peaks = tuple(max(abs(im[0]), abs(im[1])) for im in raw)
            lines.append(f"== {name}")
            domain = (Fraction(0), ns.U_MAX)
            for m in ns.M_GEMM:
                for k in range(len(steps) + 1):
                    lo_s, hi_s = ns.max_safety(
                        steps, crit_table, domain, k, m, "SCALE", peaks, bits=16
                    )
                    flag = "PASS" if lo_s >= ns.SAFETY_MIN else "FAIL"
                    lines.append(
                        f"FLAT m={m} k={k} [{ns.dec(lo_s, 8)}, {ns.dec(hi_s, 8)}] {flag}"
                    )
                    canonical.append(f"flat:{name}:{m}:{k}:{lo_s}:{hi_s}")
            lo_s, hi_s = ns.max_safety(
                steps, crit_table, domain, len(steps), 7168, "SCALE", peaks, bits=28
            )
            ns.check(lo_s >= ns.SAFETY_MIN, f"{name} full split below 33/10")
            eps = ns.eps_schedule(len(steps), len(steps), 7168, lo_s)
            pert = ns.compose(steps, crit_table, Fraction(0), ns.U_MAX, eps)
            for im in pert:
                ns.check(max(abs(im[0]), abs(im[1])) <= 4, f"{name} left [-4, 4]")
            lines.append(
                f"FINE m=7168 k={len(steps)} "
                f"[{ns.dec(lo_s, 12)}, {ns.dec(hi_s, 12)}] "
                f"{lo_s.numerator}/{lo_s.denominator} .. "
                f"{hi_s.numerator}/{hi_s.denominator}"
            )
            canonical.append(f"fine:{name}:{lo_s}:{hi_s}")
            k_tail = len(steps) - 1
            lo_t, hi_t = ns.max_safety(
                steps, crit_table, domain, k_tail, 7168, "SCALE", peaks, bits=20
            )
            ns.check(hi_t < ns.SAFETY_MIN, f"{name} plain tail still clears 33/10")
            lines.append(
                f"TAIL m=7168 k={k_tail} [{ns.dec(lo_t, 8)}, {ns.dec(hi_t, 8)}]"
            )
            canonical.append(f"tail:{name}:{lo_t}:{hi_t}")
            for k in (0, preset, len(steps) - 1, len(steps)):
                lo_a, hi_a, caps = aware_bracket(
                    steps, crit_table, peaks, k, 7168, bits=18
                )
                flag = "PASS" if lo_a >= ns.SAFETY_MIN else "FAIL"
                cap_s = ",".join(f"{c.numerator}/{c.denominator}" for c in caps)
                lines.append(
                    f"AWARE m=7168 k={k} [{ns.dec(lo_a, 8)}, {ns.dec(hi_a, 8)}] "
                    f"{flag} caps={cap_s}"
                )
                canonical.append(f"aware:{name}:{k}:{lo_a}:{hi_a}:{cap_s}")
                if k == len(steps):
                    ns.check(lo_a >= ns.SAFETY_MIN, f"{name} aware full split")
                else:
                    ns.check(hi_a < ns.SAFETY_MIN, f"{name} aware partial cleared")
    finally:
        ns.EPS_SPLIT = saved_split
        ns.EPS_PLAIN = saved_plain
    digest = hashlib.sha256("\n".join(canonical).encode("utf-8")).hexdigest()
    lines.append(f"SHA256 {digest}")
    lines.append("CERTIFICATE_OK")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
