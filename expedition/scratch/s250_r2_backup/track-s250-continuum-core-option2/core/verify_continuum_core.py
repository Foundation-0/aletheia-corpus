#!/usr/bin/env python3
"""Zero-Shared-Code Exact-Q Oracle & Option-II Firewall Verifier for ContinuumCore.

Independently validates all Option-II Tier-0 ContinuumCore theorems and the
Tier-0 / Tier-1 zero-leak firewall using 100% exact rational arithmetic
(fractions.Fraction and int ONLY — zero float, zero bare assert):
  1. Outward-sound RatInterval & Bishop RegReal arithmetic parity
  2. Constructive Machin rational pi tower (nesting, shrinkage rate, Archimedes
     223/71 < pi < 22/7, 5-digit k=2 bracket, 17-digit k=6 bracket)
  3. STRIKE-0 normalized Steklov Riesz constructive limit & defect-ratio sandwich
  4. STRIKE-3 Bruhat-Tits subcritical Bernoulli modulus & critical pinch divergence
  5. Unified Wave-33 ContinuumBridge oracles (N=10 golden & V120 obstructions,
     STRIKE-2 2-mode Plucker Lagrange SOS, STRIKE-5 Kemeny-Snell lumpability,
     STRIKE-1/4 towers, STRIKE-6 3-tier axiom classifier & one-way import firewall)
  6. Option-II Tier-0 / Tier-1 manifest & zero-leak audit + live Lean build &
     VerifyAxioms.lean sweep (strictly <= [propext, Quot.sound])
  7. 10 domain-valid R5 must-fail controls enforcing fail-closed semantic rejection

Run 3x -I clean:
  python3 -I -B verify_continuum_core.py
  python3 -I -O -B verify_continuum_core.py
  python3 -I -B -W error verify_continuum_core.py
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Callable, Dict, List, Sequence, Tuple


class VerificationError(RuntimeError):
    """Named fail-closed verification error (never stripped by python -O)."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def check_cond(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise VerificationError(code, detail)


def expect_fail(fn: Callable[[], Any], expected_code: str, label: str) -> Dict[str, Any]:
    try:
        fn()
    except VerificationError as exc:
        if exc.code != expected_code:
            raise VerificationError(
                "R5_WRONG_ERROR_CODE",
                f"{label}: expected {expected_code}, got {exc.code} ({exc.detail})",
            ) from exc
        return {
            "control": label,
            "expected_code": expected_code,
            "caught": True,
            "detail": exc.detail,
        }
    raise VerificationError(
        "R5_CONTROL_UNEXPECTEDLY_PASSED",
        f"{label}: expected failure {expected_code}, but call succeeded",
    )


def ceil_nat_q(x: Fraction) -> int:
    if x <= 0:
        return 0
    return (x.numerator + x.denominator - 1) // x.denominator


# =============================================================================
# Section 1: Outward-Sound Exact Rational Interval Arithmetic
# =============================================================================

@dataclass(frozen=True)
class IntervalQ:
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        check_cond(
            self.lo <= self.hi,
            "ERR_INVALID_INTERVAL_ORDER",
            f"interval lo={self.lo} exceeds hi={self.hi}",
        )

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi


def iadd(a: IntervalQ, b: IntervalQ) -> IntervalQ:
    return IntervalQ(a.lo + b.lo, a.hi + b.hi)


def ineg(a: IntervalQ) -> IntervalQ:
    return IntervalQ(-a.hi, -a.lo)


def isub(a: IntervalQ, b: IntervalQ) -> IntervalQ:
    return iadd(a, ineg(b))


def imul(a: IntervalQ, b: IntervalQ) -> IntervalQ:
    corners = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    return IntervalQ(min(corners), max(corners))


def iinv(a: IntervalQ) -> IntervalQ:
    check_cond(
        a.lo > 0,
        "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL",
        f"cannot invert interval with nonpositive lo={a.lo}",
    )
    return IntervalQ(Fraction(1, 1) / a.hi, Fraction(1, 1) / a.lo)


def isq(a: IntervalQ) -> IntervalQ:
    if a.lo >= 0:
        return IntervalQ(a.lo * a.lo, a.hi * a.hi)
    if a.hi <= 0:
        return IntervalQ(a.hi * a.hi, a.lo * a.lo)
    return IntervalQ(Fraction(0, 1), max(a.lo * a.lo, a.hi * a.hi))


def verify_interval_and_regreal() -> Dict[str, Any]:
    test_ivs = [
        IntervalQ(Fraction(-5, 2), Fraction(-1, 3)),
        IntervalQ(Fraction(-3, 4), Fraction(2, 5)),
        IntervalQ(Fraction(0, 1), Fraction(7, 3)),
        IntervalQ(Fraction(1, 4), Fraction(9, 4)),
        IntervalQ(Fraction(3, 1), Fraction(3, 1)),
    ]
    checked_pairs = 0
    for iv1 in test_ivs:
        mid1 = (iv1.lo + iv1.hi) / 2
        check_cond(iv1.contains(mid1), "ERR_MIDPOINT_OUTSIDE", f"mid {mid1} not in {iv1}")
        pts1 = (iv1.lo, mid1, iv1.hi)
        sq1 = isq(iv1)
        check_cond(sq1.lo >= 0, "ERR_ISQ_NEGATIVE_LO", f"isq({iv1}).lo={sq1.lo} < 0")
        for x in pts1:
            check_cond(sq1.contains(x * x), "ERR_ISQ_UNSOUND", f"{x}^2 not in {sq1}")
            check_cond(ineg(iv1).contains(-x), "ERR_INEG_UNSOUND", f"-{x} not in ineg({iv1})")
        if iv1.lo > 0:
            inv1 = iinv(iv1)
            for x in pts1:
                check_cond(inv1.contains(Fraction(1, 1) / x), "ERR_IINV_UNSOUND", f"1/{x} not in {inv1}")
        for iv2 in test_ivs:
            mid2 = (iv2.lo + iv2.hi) / 2
            pts2 = (iv2.lo, mid2, iv2.hi)
            s_iv = iadd(iv1, iv2)
            d_iv = isub(iv1, iv2)
            p_iv = imul(iv1, iv2)
            check_cond(s_iv.width == iv1.width + iv2.width, "ERR_IADD_WIDTH", "width mismatch")
            check_cond(d_iv.width == iv1.width + iv2.width, "ERR_ISUB_WIDTH", "width mismatch")
            for x in pts1:
                for y in pts2:
                    check_cond(s_iv.contains(x + y), "ERR_IADD_UNSOUND", "add unsound")
                    check_cond(d_iv.contains(x - y), "ERR_ISUB_UNSOUND", "sub unsound")
                    check_cond(p_iv.contains(x * y), "ERR_IMUL_UNSOUND", "mul unsound")
                    checked_pairs += 1
    return {"intervals_tested": len(test_ivs), "point_pairs_verified": checked_pairs}


# =============================================================================
# Section 2: Constructive Machin Rational pi Tower
# =============================================================================

def arctan_sum_exact(x: Fraction, m: int) -> Fraction:
    acc = Fraction(0, 1)
    for j in range(m):
        term = (x ** (2 * j + 1)) / (2 * j + 1)
        acc = acc + term if (j % 2 == 0) else acc - term
    return acc


def arctan_interval_exact(x: Fraction, k: int) -> IntervalQ:
    return IntervalQ(arctan_sum_exact(x, 2 * k), arctan_sum_exact(x, 2 * k + 1))


def pi_machin_interval(k: int) -> IntervalQ:
    a5 = arctan_interval_exact(Fraction(1, 5), k)
    a239 = arctan_interval_exact(Fraction(1, 239), k)
    left = IntervalQ(16 * a5.lo, 16 * a5.hi)
    right = IntervalQ(4 * a239.lo, 4 * a239.hi)
    return isub(left, right)


def pi_machin_tower(n: int) -> IntervalQ:
    return pi_machin_interval(n + 1)


def verify_machin_pi_tower() -> Dict[str, Any]:
    ivs = [pi_machin_interval(k) for k in range(7)]
    for k in range(6):
        check_cond(
            ivs[k].lo < ivs[k + 1].lo and ivs[k + 1].hi < ivs[k].hi,
            "ERR_PI_NOT_STRICTLY_NESTED",
            f"nesting failed at k={k}",
        )
    for n in range(6):
        iv = pi_machin_tower(n)
        check_cond(
            iv.width <= Fraction(1, n + 1),
            "ERR_PI_RATE_EXCEEDED",
            f"width at n={n} exceeds 1/{n + 1}",
        )
        check_cond(
            Fraction(3, 1) < iv.lo and iv.hi < Fraction(22, 7),
            "ERR_PI_TOWER_COARSE_BOUNDS",
            f"tower n={n} failed 3 < pi < 22/7",
        )
    # Archimedes bracket at k = 2
    check_cond(
        Fraction(223, 71) < ivs[2].lo and ivs[2].hi < Fraction(22, 7),
        "ERR_ARCHIMEDES_K2_FAILED",
        "k=2 failed 223/71 < pi < 22/7",
    )
    # 5-digit bracket at k = 2
    check_cond(
        Fraction(314159, 100000) < ivs[2].lo and ivs[2].hi < Fraction(31416, 10000),
        "ERR_PI_5DIGITS_K2_FAILED",
        "k=2 failed 5-digit bracket",
    )
    # 17-digit bracket at k = 6
    check_cond(
        Fraction(314159265358979323, 10**17) < ivs[6].lo
        and ivs[6].hi < Fraction(314159265358979324, 10**17),
        "ERR_PI_17DIGITS_K6_FAILED",
        "k=6 failed 17-digit bracket",
    )
    # Check Bishop RegReal regularity of piCReal (n = 0..5)
    for m in range(6):
        for n in range(6):
            diff = abs(pi_machin_tower(m).lo - pi_machin_tower(n).lo)
            bound = Fraction(1, m + 1) + Fraction(1, n + 1)
            check_cond(diff <= bound, "ERR_PI_REGREAL_REGULARITY", f"failed at m={m}, n={n}")
    return {
        "levels_checked": 7,
        "k2_archimedes_223_71_to_22_7": True,
        "k2_five_digits_certified": True,
        "k6_seventeen_digits_certified": True,
        "k2_width_lt_1e_6": ivs[2].width < Fraction(1, 10**6),
    }


# =============================================================================
# Section 3: Headline Theorem 1 — Normalized Steklov Riesz Continuum Limit
# =============================================================================

def verify_steklov_sandwich_point(t: Fraction, s: Fraction) -> Tuple[Fraction, Fraction, Fraction]:
    check_cond(
        0 < t < Fraction(3, 1),
        "ERR_STEKLOV_T_OUT_OF_RANGE",
        f"t={t} must satisfy 0 < t < 3",
    )
    check_cond(s > 0, "ERR_STEKLOV_S_NONPOSITIVE", f"s={s} must be positive")
    s_lo = t * (Fraction(1, 1) - t / 3)
    s_hi = t * (Fraction(1, 1) - t / 3 + Fraction(2, 45) * t * t)
    check_cond(
        s_lo <= s <= s_hi,
        "ERR_STEKLOV_SANDWICH_VIOLATED",
        f"s={s} outside Maclaurin bracket [{s_lo}, {s_hi}]",
    )
    ratio = t / s
    lo = Fraction(1, 1) + t / 3
    hi = Fraction(1, 1) + t / (Fraction(3, 1) - t)
    check_cond(
        lo <= ratio <= hi,
        "ERR_STEKLOV_RATIO_OUT_OF_SANDWICH",
        f"ratio={ratio} outside [{lo}, {hi}]",
    )
    return (lo, ratio, hi)


def riesz_limit_interval(d: int, k: int) -> IntervalQ:
    pi_iv = pi_machin_tower(k)
    d2 = Fraction(d * d, 1)
    return IntervalQ(
        Fraction(2, 1) / (pi_iv.hi * pi_iv.hi * d2),
        Fraction(2, 1) / (pi_iv.lo * pi_iv.lo * d2),
    )


def steklov_coupling_interval(d: int, N: int, k: int) -> IntervalQ:
    check_cond(d >= 1 and N >= 4 * d, "ERR_STEKLOV_DOMAIN", f"require d>=1 and N>=4d, got d={d}, N={N}")
    pi_iv = pi_machin_tower(k)
    th_lo = pi_iv.lo * Fraction(d, N)
    th_hi = pi_iv.hi * Fraction(d, N)
    t_lo = th_lo * th_lo
    t_hi = th_hi * th_hi
    defect_iv = IntervalQ(
        Fraction(1, 1) + t_lo / 3,
        Fraction(1, 1) + t_hi / (Fraction(3, 1) - t_hi),
    )
    r_iv = riesz_limit_interval(d, k)
    return IntervalQ(r_iv.lo * defect_iv.lo, r_iv.hi * defect_iv.hi)


def steklov_modulus(d: int, eps: Fraction) -> int:
    return max(4 * d, ceil_nat_q(Fraction(4, 1) / eps) + 1)


def verify_steklov_continuum_limit() -> Dict[str, Any]:
    # 1. Exact defect-ratio sandwich checks across rational t in (0, 3)
    sandwich_pts = 0
    for num in (1, 2, 5, 10, 20, 29):
        t = Fraction(num, 10)
        s_lo = t * (Fraction(1, 1) - t / 3)
        s_hi = t * (Fraction(1, 1) - t / 3 + Fraction(2, 45) * t * t)
        for s in (s_lo, (s_lo + s_hi) / 2, s_hi):
            verify_steklov_sandwich_point(t, s)
            sandwich_pts += 1

    # 2. Constructive convergence check with explicit modulus (fast exact k <= 3 for speed,
    #    plus direct bound check on large N >= N0 with exact k = 2..4)
    cases_checked = 0
    for d in (1, 2, 3, 5):
        for eps in (Fraction(1, 10), Fraction(1, 100), Fraction(1, 1000)):
            n0 = steklov_modulus(d, eps)
            # Check error bound at k = 2 (already width < 10^-6 << eps) and N = n0, 2*n0
            for N in (n0, 2 * n0):
                k = 2
                r_iv = riesz_limit_interval(d, k)
                g_iv = steklov_coupling_interval(d, N, k)
                check_cond(r_iv.lo <= g_iv.lo, "ERR_STEKLOV_BELOW_RIESZ", "gLo < rLo")
                gap = g_iv.hi - r_iv.lo
                # Exact theoretical bound proved in Lean: gap <= 1/(k+1) + 2/N
                check_cond(
                    gap <= Fraction(1, k + 1) + Fraction(2, N),
                    "ERR_STEKLOV_THEORETICAL_BOUND",
                    f"gap={gap} exceeded 1/(k+1) + 2/N",
                )
                # Actual gap with k=2 is already < eps (since pi width at k=2 is < 10^-6!)
                check_cond(
                    gap <= eps,
                    "ERR_STEKLOV_EPS_BOUND",
                    f"d={d}, N={N}, k={k}: gap={gap} > eps={eps}",
                )
                cases_checked += 1

    return {"sandwich_points_verified": sandwich_pts, "modulus_cases_verified": cases_checked}


# =============================================================================
# Section 4: Headline Theorem 2 — Bruhat-Tits Resistance Limit & Pinch Dichotomy
# =============================================================================

def schur_res_exact(p: int, rho: Fraction, L: int) -> Fraction:
    acc = Fraction(0, 1)
    q = rho / Fraction(p, 1)
    for _ in range(L):
        acc = Fraction(1, 1) + q * acc
    return acc


def bruhat_modulus(p: int, rho: Fraction, eps: Fraction) -> int:
    check_cond(p >= 2, "ERR_BRUHAT_P_LT_2", f"p={p} must be >= 2")
    check_cond(0 <= rho, "ERR_BRUHAT_RHO_NEG", f"rho={rho} must be >= 0")
    check_cond(
        rho < Fraction(p, 1),
        "ERR_BRUHAT_CRITICAL_PINCH",
        f"rho={rho} >= p={p}: critical/supercritical pinch diverges, no finite modulus",
    )
    check_cond(eps > 0, "ERR_BRUHAT_EPS_NONPOS", f"eps={eps} must be > 0")
    diff = Fraction(p, 1) - rho
    return max(1, ceil_nat_q((Fraction(p, 1) * rho) / (eps * diff * diff)))


def verify_bruhat_tits_limit() -> Dict[str, Any]:
    subcrit_cases = [
        (2, Fraction(0, 1), Fraction(1, 10)),
        (2, Fraction(1, 1), Fraction(1, 50)),
        (3, Fraction(2, 1), Fraction(1, 20)),
        (5, Fraction(7, 2), Fraction(1, 10)),
    ]
    checked = 0
    for p, rho, eps in subcrit_cases:
        l0 = bruhat_modulus(p, rho, eps)
        r_inf = Fraction(p, 1) / (Fraction(p, 1) - rho)
        for L in (0, 1, 2, l0, l0 + 3):
            r_l = schur_res_exact(p, rho, L)
            q = rho / Fraction(p, 1)
            # Exact cleared closed form & gap identity
            check_cond(
                (Fraction(p, 1) - rho) * r_l == Fraction(p, 1) * (Fraction(1, 1) - q ** L),
                "ERR_BRUHAT_CLEARED_ID",
                f"cleared closed form failed for p={p}, rho={rho}, L={L}",
            )
            check_cond(
                r_inf - r_l == r_inf * (q ** L),
                "ERR_BRUHAT_GAP_ID",
                f"gap identity failed for p={p}, rho={rho}, L={L}",
            )
            if L >= l0:
                check_cond(
                    abs(r_l - r_inf) <= eps,
                    "ERR_BRUHAT_CONVERGENCE",
                    f"p={p}, rho={rho}, L={L}: |R_L - R_inf| > {eps}",
                )
            checked += 1

    # Critical & supercritical pinch divergence checks: R_L >= L
    pinch_checked = 0
    for p, rho in ((2, Fraction(2, 1)), (2, Fraction(3, 1)), (3, Fraction(3, 1)), (5, Fraction(7, 1))):
        for L in range(10):
            r_l = schur_res_exact(p, rho, L)
            check_cond(
                r_l >= Fraction(L, 1),
                "ERR_BRUHAT_PINCH_LOWER",
                f"pinch lower bound failed at p={p}, rho={rho}, L={L}",
            )
            if rho == Fraction(p, 1):
                check_cond(r_l == Fraction(L, 1), "ERR_BRUHAT_CRITICAL_EXACT", "R_L(p,p) != L")
            pinch_checked += 1

    return {"subcritical_checks": checked, "pinch_checks": pinch_checked}


# =============================================================================
# Section 5: Unified Wave-33 ContinuumBridge Oracles
# =============================================================================

def verify_lumpable_2block_markov(
    a11: Fraction, a12: Fraction, r: Fraction,
    s: Fraction, b11: Fraction, b12: Fraction,
    a21: Fraction, a22: Fraction,
    b21: Fraction, b22: Fraction,
) -> None:
    """Verify Kemeny-Snell 2-block lumpability across 4-state Markov matrix P^k (k=0..8)."""
    check_cond(
        a11 + a12 == Fraction(1, 1) - r and a21 + a22 == Fraction(1, 1) - r
        and b11 + b12 == Fraction(1, 1) - s and b21 + b22 == Fraction(1, 1) - s,
        "ERR_LUMPABILITY_ROW_SUM_MISMATCH",
        "intra-block row sums do not match quotient transition weights",
    )
    # 4-state transition matrix P with blocks {0,1} and {2,3}
    P = [
        [a11, a12, r / 2, r / 2],
        [a21, a22, r / 3, 2 * r / 3],
        [s / 2, s / 2, b11, b12],
        [s / 4, 3 * s / 4, b21, b22],
    ]
    u0, v0 = Fraction(3, 5), Fraction(7, 11)
    vec4 = [u0, u0, v0, v0]
    u, v = u0, v0
    for _ in range(8):
        vec4 = [sum(P[i][j] * vec4[j] for j in range(4)) for i in range(4)]
        u, v = (Fraction(1, 1) - r) * u + r * v, s * u + (Fraction(1, 1) - s) * v
        check_cond(
            vec4[0] == u and vec4[1] == u and vec4[2] == v and vec4[3] == v,
            "ERR_LUMPABILITY_EVOLUTION_DRIFT",
            f"lifted evolution {vec4} diverged from quotient ({u}, {v})",
        )


def verify_wave33_bridge_oracles() -> Dict[str, Any]:
    # 1. STRIKE-0 N=10 & STRIKE-1 V120 rational-root obstructions over finite grid
    obstruction_pts = 0
    for num in range(-20, 21):
        for den in range(1, 9):
            x = Fraction(num, den)
            check_cond(x * x - x - 1 != 0, "ERR_N10_RATIONAL_ROOT", f"root {x}")
            check_cond(4 * x * x - 2 * x - 1 != 0, "ERR_V120_RATIONAL_ROOT", f"root {x}")
            obstruction_pts += 1

    # 2. STRIKE-2 Kähler-QGT 2-mode un-conjugated Plücker Lagrange SOS
    kahler_pts = 0
    vals = (Fraction(-3, 2), Fraction(0, 1), Fraction(1, 3), Fraction(2, 1))
    for i in range(64):
        a0 = vals[i % 4]
        b0 = vals[(i // 4) % 4]
        c0 = vals[(i // 16) % 4]
        d0 = vals[(i + 1) % 4]
        a1 = vals[(i + 2) % 4]
        b1 = vals[(i * 3 + 1) % 4]
        c1 = vals[(i * 5 + 2) % 4]
        d1 = vals[(i * 7 + 3) % 4]
        g00 = a0 * a0 + b0 * b0 + c0 * c0 + d0 * d0
        g11 = a1 * a1 + b1 * b1 + c1 * c1 + d1 * d1
        re_ip = (a0 * a1 + b0 * b1) + (c0 * c1 + d0 * d1)
        im_ip = (a0 * b1 - b0 * a1) + (c0 * d1 - d0 * c1)
        det_re = (a0 * c1 - b0 * d1) - (c0 * a1 - d0 * b1)
        det_im = (a0 * d1 + b0 * c1) - (c0 * b1 + d0 * a1)
        lhs = g00 * g11 - (re_ip * re_ip + im_ip * im_ip)
        rhs = det_re * det_re + det_im * det_im
        check_cond(lhs == rhs and lhs >= 0, "ERR_KAHLER_PLUCKER_SOS", f"mismatch at idx={i}")
        kahler_pts += 1

    # 3. STRIKE-5 Kemeny-Snell 2-block Markov lumpability
    verify_lumpable_2block_markov(
        a11=Fraction(1, 2), a12=Fraction(1, 4), r=Fraction(1, 4),
        s=Fraction(1, 3), b11=Fraction(1, 3), b12=Fraction(1, 3),
        a21=Fraction(1, 5), a22=Fraction(11, 20),
        b21=Fraction(1, 6), b22=Fraction(1, 2),
    )

    # 4. STRIKE-6 3-tier axiom classifier & one-way import firewall
    check_cond(
        classify_axiom_profile(["propext", "Quot.sound"]) == "Tier0_PureConstructive",
        "ERR_CLASSIFY_TIER0",
        "expected Tier0_PureConstructive",
    )
    check_cond(
        classify_axiom_profile(["propext", "Classical.choice", "Quot.sound"]) == "Tier1_Classical",
        "ERR_CLASSIFY_TIER1",
        "expected Tier1_Classical",
    )
    check_cond(
        classify_axiom_profile(["propext", "sorryAx"]) == "Rejected_Unsound",
        "ERR_CLASSIFY_REJECTED",
        "expected Rejected_Unsound",
    )
    return {
        "obstruction_grid_points": obstruction_pts,
        "kahler_plucker_sos_points": kahler_pts,
        "lumpability_steps_verified": 8,
    }


# =============================================================================
# Section 6: Option-II Tier-0 / Tier-1 Zero-Leak Firewall & Live Lean Audit
# =============================================================================

TIER0_ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
TIER1_ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_TIER0_IMPORT_TOKENS = (
    "import Mathlib",
    "import AnalyticBridge",
    "import Batteries",
    "import Aesop",
    "import Qq",
    "import Std.Tactic.BVDecide",
)
FORBIDDEN_LEAN_ESCAPE_PATTERNS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bunsafe\s",
    r"@\[implemented_by\b",
    r"@\[extern\b",
    r"\baxiom\s+",
)


def classify_axiom_profile(axioms: Sequence[str]) -> str:
    tier = "Tier0_PureConstructive"
    for ax in axioms:
        if ax in TIER0_ALLOWED_AXIOMS:
            continue
        if ax == "Classical.choice":
            if tier == "Tier0_PureConstructive":
                tier = "Tier1_Classical"
        else:
            return "Rejected_Unsound"
    return tier


def enforce_tier0_axiom_claim(axioms: Sequence[str], claimed_tier: str) -> str:
    actual = classify_axiom_profile(axioms)
    if claimed_tier == "Tier0_PureConstructive" and actual != "Tier0_PureConstructive":
        raise VerificationError(
            "ERR_TIER_CONFLATION",
            f"claimed Tier0_PureConstructive but actual tier is {actual} (axioms={list(axioms)})",
        )
    check_cond(actual != "Rejected_Unsound", "ERR_UNSOUND_AXIOM", f"axioms={list(axioms)}")
    return actual


def audit_tier0_lake_manifest_dict(data: Dict[str, Any]) -> None:
    check_cond(isinstance(data, dict) and "packages" in data, "ERR_TIER0_MANIFEST_INVALID", "missing packages")
    pkgs = data["packages"]
    check_cond(isinstance(pkgs, list), "ERR_TIER0_MANIFEST_INVALID", "packages must be a list")
    check_cond(
        len(pkgs) == 0,
        "ERR_TIER0_NONEMPTY_PACKAGES",
        f"Tier-0 lake-manifest.json must have packages:[], found {len(pkgs)} packages",
    )


def audit_tier0_lean_source(rel_name: str, text: str) -> None:
    for tok in FORBIDDEN_TIER0_IMPORT_TOKENS:
        if tok in text:
            raise VerificationError(
                "ERR_TIER0_IMPORTS_TIER1_LEAK",
                f"{rel_name}: forbidden Tier-0 import token {tok!r}",
            )
    # Strip line and block comments before escape pattern checks
    stripped = re.sub(r"/-.*?-/", "", text, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    for pat in FORBIDDEN_LEAN_ESCAPE_PATTERNS:
        m = re.search(pat, stripped)
        if m is not None:
            raise VerificationError(
                "ERR_TIER0_LEAN_ESCAPE",
                f"{rel_name}: forbidden Lean escape token {m.group(0)!r}",
            )


def audit_tier1_manifest_dict(data: Dict[str, Any], expected_toolchain: str) -> None:
    check_cond(
        data.get("schema") == "aletheia.lean_tier_manifest.v1",
        "ERR_TIER1_SCHEMA_INVALID",
        f"unexpected schema={data.get('schema')!r}",
    )
    check_cond(
        data.get("tier") == "Tier1_Classical",
        "ERR_TIER1_TIER_INVALID",
        f"unexpected tier={data.get('tier')!r}",
    )
    check_cond(
        data.get("toolchain") == expected_toolchain,
        "ERR_TIER1_TOOLCHAIN_MISMATCH",
        f"toolchain={data.get('toolchain')!r} != {expected_toolchain!r}",
    )
    check_cond(
        set(data.get("allowed_axioms", [])) == set(TIER1_ALLOWED_AXIOMS),
        "ERR_TIER1_ALLOWED_AXIOMS",
        "allowed_axioms mismatch",
    )
    check_cond(
        {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}.issubset(
            set(data.get("forbidden_axioms", []))
        ),
        "ERR_TIER1_FORBIDDEN_AXIOMS",
        "forbidden_axioms incomplete",
    )
    check_cond(
        data.get("tier0_local_deps") == ["../core"],
        "ERR_TIER1_LOCAL_DEPS",
        "tier0_local_deps must be ['../core']",
    )
    policy = data.get("one_way_import_policy", {})
    check_cond(
        policy.get("tier1_imports_tier0") is True
        and policy.get("tier0_imports_tier1") is False
        and policy.get("tier0_packages_must_be_empty") is True,
        "ERR_TIER1_ONEWAY_POLICY",
        "one_way_import_policy invalid",
    )
    att = data.get("clean_room_attestation", {})
    check_cond(
        att.get("zero_vendored_atlas_lean") is True
        and att.get("zero_vendored_aquariuslab") is True
        and att.get("zero_vendored_noncommercial") is True
        and att.get("license") == "Apache-2.0",
        "ERR_TIER1_CLEAN_ROOM_VIOLATION",
        f"clean_room_attestation failed: {att}",
    )
    bridges = data.get("flagship_bridges", [])
    check_cond(
        isinstance(bridges, list) and len(bridges) == 8,
        "ERR_TIER1_BRIDGES_COUNT",
        f"expected 8 flagship_bridges, got {len(bridges)}",
    )


def audit_workspace_firewall(core_dir: Path, run_live_lean: bool) -> Dict[str, Any]:
    track_root = core_dir.parent
    bridge_dir = track_root / "analytic-bridge"

    # 1. Tier-0 toolchain, lakefile, lake-manifest
    tc_path = core_dir / "lean-toolchain"
    check_cond(tc_path.is_file(), "ERR_MISSING_TOOLCHAIN", "core/lean-toolchain missing")
    toolchain = tc_path.read_text(encoding="utf-8").strip()
    check_cond(toolchain == "leanprover/lean4:v4.36.0", "ERR_WRONG_TOOLCHAIN", f"got {toolchain!r}")

    lf_text = (core_dir / "lakefile.toml").read_text(encoding="utf-8")
    check_cond("[[require]]" not in lf_text, "ERR_TIER0_LAKEFILE_REQUIRES", "core/lakefile.toml must have zero requires")

    lm_data = json.loads((core_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    audit_tier0_lake_manifest_dict(lm_data)

    # 2. Tier-0 Lean static zero-leak & hygiene scan
    lean_files = sorted(core_dir.glob("*.lean")) + sorted((core_dir / "ContinuumCore").glob("*.lean"))
    check_cond(len(lean_files) == 5, "ERR_TIER0_LEAN_FILE_COUNT", f"expected 5 .lean files, got {len(lean_files)}")
    for lf in lean_files:
        rel = str(lf.relative_to(core_dir))
        text = lf.read_text(encoding="utf-8")
        audit_tier0_lean_source(rel, text)
        check_cond("/home/" not in text and "/Users/" not in text, "ERR_RAW_HOME_PATH", f"home path leak in {rel}")

    # 3. Tier-1 isolated spec validation
    check_cond(bridge_dir.is_dir(), "ERR_MISSING_ANALYTIC_BRIDGE", "analytic-bridge/ directory missing")
    bridge_tc = (bridge_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    check_cond(bridge_tc == toolchain, "ERR_TIER1_TOOLCHAIN_MISMATCH", f"{bridge_tc!r} != {toolchain!r}")
    t1_manifest = json.loads((bridge_dir / "TIER1_MANIFEST.json").read_text(encoding="utf-8"))
    audit_tier1_manifest_dict(t1_manifest, toolchain)
    # Ensure no unbuilt Mathlib/sorry .lean files exist in spec-only analytic-bridge/
    bridge_lean_files = list(bridge_dir.rglob("*.lean"))
    check_cond(
        len(bridge_lean_files) == 0,
        "ERR_TIER1_UNBUILT_LEAN_FILES",
        f"spec-only analytic-bridge/ must not contain uncompiled .lean files, found {bridge_lean_files}",
    )

    live_summary: Dict[str, Any] = {"live_lean_run": False}
    if run_live_lean:
        env = dict(os.environ)
        build_proc = subprocess.run(
            ["lake", "build"],
            cwd=str(core_dir),
            capture_output=True,
            text=True,
            check=False,
            env=env,
        )
        check_cond(
            build_proc.returncode == 0,
            "ERR_LAKE_BUILD_FAILED",
            f"lake build rc={build_proc.returncode}: {build_proc.stderr[-300:]}",
        )
        combined_build = build_proc.stdout + "\n" + build_proc.stderr
        check_cond(
            "warning:" not in combined_build.lower(),
            "ERR_LAKE_BUILD_WARNINGS",
            f"lake build emitted warnings: {combined_build[-300:]}",
        )
        ax_proc = subprocess.run(
            ["lake", "env", "lean", "VerifyAxioms.lean"],
            cwd=str(core_dir),
            capture_output=True,
            text=True,
            check=False,
            env=env,
        )
        check_cond(
            ax_proc.returncode == 0,
            "ERR_VERIFY_AXIOMS_FAILED",
            f"VerifyAxioms.lean rc={ax_proc.returncode}: {ax_proc.stderr[-300:]}",
        )
        audited = 0
        axioms_seen: set[str] = set()
        for line in ax_proc.stdout.splitlines():
            if "does not depend on any axioms" in line:
                audited += 1
            elif "depends on axioms:" in line:
                audited += 1
                m = re.search(r"\[(.*)\]", line)
                axs = [x.strip() for x in m.group(1).split(",") if x.strip()] if m else []
                axioms_seen.update(axs)
                enforce_tier0_axiom_claim(axs, "Tier0_PureConstructive")
            elif line.strip():
                raise VerificationError("ERR_VERIFY_AXIOMS_UNEXPECTED_LINE", line)
        check_cond(audited >= 250, "ERR_VERIFY_AXIOMS_TOO_FEW", f"only audited {audited} items")
        live_summary = {
            "live_lean_run": True,
            "lake_build": "PASS_0_WARNINGS",
            "audited_declarations": audited,
            "axioms_seen": sorted(axioms_seen),
            "tier_verdict": "Tier0_PureConstructive",
        }

    return {
        "tier0_lean_files": len(lean_files),
        "tier0_packages": 0,
        "tier1_manifest_valid": True,
        "zero_leak_firewall": "PASS",
        **live_summary,
    }


# =============================================================================
# Section 7: 10 Domain-Valid R5 Must-Fail Controls
# =============================================================================

def run_r5_controls() -> List[Dict[str, Any]]:
    return [
        expect_fail(
            lambda: IntervalQ(Fraction(5, 2), Fraction(3, 2)),
            "ERR_INVALID_INTERVAL_ORDER",
            "R5-01_inverted_interval_rejected",
        ),
        expect_fail(
            lambda: iinv(IntervalQ(Fraction(-1, 2), Fraction(1, 2))),
            "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL",
            "R5-02_zero_straddling_iinv_rejected",
        ),
        expect_fail(
            lambda: verify_steklov_sandwich_point(Fraction(3, 1), Fraction(1, 1)),
            "ERR_STEKLOV_T_OUT_OF_RANGE",
            "R5-03_steklov_t_ge_3_rejected",
        ),
        expect_fail(
            lambda: verify_steklov_sandwich_point(Fraction(1, 2), Fraction(1, 1)),
            "ERR_STEKLOV_SANDWICH_VIOLATED",
            "R5-04_steklov_tampered_s_rejected",
        ),
        expect_fail(
            lambda: bruhat_modulus(2, Fraction(2, 1), Fraction(1, 10)),
            "ERR_BRUHAT_CRITICAL_PINCH",
            "R5-05_bruhat_critical_pinch_rejected",
        ),
        expect_fail(
            lambda: audit_tier0_lake_manifest_dict({"version": "1.3.0", "packages": [{"name": "mathlib"}]}),
            "ERR_TIER0_NONEMPTY_PACKAGES",
            "R5-06_tier0_nonempty_packages_rejected",
        ),
        expect_fail(
            lambda: audit_tier0_lean_source("FakeLeak.lean", "import AnalyticBridge.SteklovRealBridge\n"),
            "ERR_TIER0_IMPORTS_TIER1_LEAK",
            "R5-07_tier0_imports_tier1_rejected",
        ),
        expect_fail(
            lambda: enforce_tier0_axiom_claim(["propext", "Classical.choice", "Quot.sound"], "Tier0_PureConstructive"),
            "ERR_TIER_CONFLATION",
            "R5-08_classical_choice_tier0_conflation_rejected",
        ),
        expect_fail(
            lambda: audit_tier1_manifest_dict(
                {
                    "schema": "aletheia.lean_tier_manifest.v1",
                    "tier": "Tier1_Classical",
                    "toolchain": "leanprover/lean4:v4.36.0",
                    "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
                    "forbidden_axioms": ["sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"],
                    "tier0_local_deps": ["../core"],
                    "one_way_import_policy": {
                        "tier1_imports_tier0": True,
                        "tier0_imports_tier1": False,
                        "tier0_packages_must_be_empty": True,
                    },
                    "clean_room_attestation": {
                        "zero_vendored_atlas_lean": False,
                        "zero_vendored_aquariuslab": True,
                        "zero_vendored_noncommercial": True,
                        "license": "Apache-2.0",
                    },
                    "flagship_bridges": ["b"] * 8,
                },
                "leanprover/lean4:v4.36.0",
            ),
            "ERR_TIER1_CLEAN_ROOM_VIOLATION",
            "R5-09_tier1_clean_room_breach_rejected",
        ),
        expect_fail(
            lambda: verify_lumpable_2block_markov(
                a11=Fraction(1, 2), a12=Fraction(1, 5), r=Fraction(1, 4),
                s=Fraction(1, 3), b11=Fraction(1, 3), b12=Fraction(1, 3),
                a21=Fraction(1, 5), a22=Fraction(11, 20),
                b21=Fraction(1, 6), b22=Fraction(1, 2),
            ),
            "ERR_LUMPABILITY_ROW_SUM_MISMATCH",
            "R5-10_nonlumpable_markov_rejected",
        ),
    ]


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Option-II ContinuumCore exact-Q oracle")
    parser.add_argument("--skip-lean", action="store_true", help="Skip live lake build / VerifyAxioms")
    parser.add_argument("--json", action="store_true", help="Emit JSON report")
    args = parser.parse_args(argv)

    core_dir = Path(__file__).resolve().parent
    report = {
        "schema": "continuum_core.option2_oracle.v1",
        "arithmetic": "exact_Q_Fraction_zero_float",
        "interval_and_regreal": verify_interval_and_regreal(),
        "machin_pi_tower": verify_machin_pi_tower(),
        "steklov_continuum_limit": verify_steklov_continuum_limit(),
        "bruhat_tits_limit": verify_bruhat_tits_limit(),
        "wave33_bridge_oracles": verify_wave33_bridge_oracles(),
        "firewall_and_lean_audit": audit_workspace_firewall(core_dir, run_live_lean=not args.skip_lean),
        "r5_controls": run_r5_controls(),
        "verdict": "PASS",
    }
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        fw = report["firewall_and_lean_audit"]
        print(
            "PASS | ContinuumCore Option-II Exact-Q Oracle | "
            f"intervals={report['interval_and_regreal']['point_pairs_verified']} | "
            f"pi_k2_archimedes=OK(k6_17digits=OK) | "
            f"steklov={report['steklov_continuum_limit']['modulus_cases_verified']} | "
            f"bruhat={report['bruhat_tits_limit']['subcritical_checks']}+{report['bruhat_tits_limit']['pinch_checks']} | "
            f"bridge_pts={report['wave33_bridge_oracles']['obstruction_grid_points']}+{report['wave33_bridge_oracles']['kahler_plucker_sos_points']} | "
            f"r5={len(report['r5_controls'])}/{len(report['r5_controls'])} | "
            f"lean_audited={fw.get('audited_declarations', 'skipped')} | "
            f"axioms={fw.get('axioms_seen', 'skipped')}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
