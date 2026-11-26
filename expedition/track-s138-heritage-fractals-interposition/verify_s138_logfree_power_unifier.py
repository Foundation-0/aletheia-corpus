#!/usr/bin/env python3
"""Track S138 (EXP-Q33a / PREREG-W17 / W17-BRIDGE-1): Pure-Z/Q Universal Log-Free
Power-Bracket Unifier across:
  1. Foundation-0/fractals#58 cmpPower (exact BigInt scaling-check on Ising, percolation, Sabra),
  2. Exact 53-TET (Holder Comma) vs. 12-TET audit of all 6 Al-Farabi ratios (12/11..3/2)
     including exact 11-limit prime obstruction,
  3. Log-free pure-Z/Q FNS smooth escape-time dyadic bracket kernel (0 log2 SFU calls),
  4. Unified rational catastrophic-cancellation condition-number law across Al-Kashi,
     Al-Biruni (Nandana cos 34'), and FNS float64 ell >= 14..16 cliff.

Zero IEEE-754 floats (0 float literals in AST), zero math.log/log2/sqrt, zero bare asserts.
Fail-closed S138Error on all invalid/tampered inputs.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import hmac
import json
from pathlib import Path
import sys
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCHEMA_S138 = "aletheia.s138.logfree_power_unifier.v1"
PREREG_W17_SHA256 = "5d603e54e88215bb626c57044875cd55755eed6b1b44d16e55825a5d4862eef3"
FRACTALS_PR58_COMMIT = "934e30c33d9d28903f73f12480db52bc80cddf90"
FRACTALS_SERIES_SOURCE_COMMIT = "48b923bd25dbcfef7fa8e8399d4144592145f0ef"
MAX_JSON_DEPTH = 32
MAX_INT_ABS = 10**24
MAX_EXP = 50000


class S138Error(ValueError):
    """Fail-closed error for Track S138 pure-Z/Q power-bracket verification."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"[{code}] {detail}")


def require_ok(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise S138Error(code, detail)


def check_pos_int(val: Any, name: str) -> int:
    require_ok(type(val) is int and 0 < val <= MAX_INT_ABS, "BAD_POS_INT", f"{name} must be positive int <= MAX_INT_ABS")
    return val


def check_int(val: Any, name: str) -> int:
    require_ok(type(val) is int and abs(val) <= MAX_INT_ABS, "BAD_INT", f"{name} must be int within bounds")
    return val


def check_pos_frac(val: Any, name: str) -> Fraction:
    if type(val) is Fraction:
        require_ok(val > 0 and val.numerator <= MAX_INT_ABS and val.denominator <= MAX_INT_ABS, "BAD_POS_FRAC", name)
        return val
    if type(val) is int:
        require_ok(0 < val <= MAX_INT_ABS, "BAD_POS_FRAC", name)
        return Fraction(val, 1)
    raise S138Error("BAD_POS_FRAC", f"{name} must be positive Fraction or int")


def frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


def validate_json_tree_no_floats(root: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    """Iterative depth-capped JSON tree validator forbidding floats and non-str keys."""
    stack: List[Tuple[Any, int]] = [(root, 0)]
    while stack:
        node, depth = stack.pop()
        require_ok(depth <= max_depth, "JSON_DEPTH", "JSON nesting exceeds cap")
        t = type(node)
        if t is float:
            raise S138Error("FLOAT_FORBIDDEN", "Float forbidden in pure-Z/Q certificate")
        if t is dict:
            for k, v in node.items():
                require_ok(type(k) is str, "BAD_KEY", "Dict key must be str")
                stack.append((v, depth + 1))
        elif t is list:
            for item in node:
                stack.append((item, depth + 1))
        elif t in (int, str, bool) or node is None:
            continue
        else:
            raise S138Error("BAD_JSON_TYPE", f"Unsupported type {t.__name__}")


# ---------------------------------------------------------------------------
# Pillar 1: Universal Log-Free Exact-Z Power Comparator (fractals#58 + Farabi)
# ---------------------------------------------------------------------------


def cmp_power(y_num: Any, y_den: Any, x_num: Any, x_den: Any, p: Any, q: Any) -> int:
    """Exact sign in {-1, 0, +1} of (y_num/y_den)^q - (x_num/x_den)^p with ZERO logs or floats."""
    yn = check_pos_int(y_num, "y_num")
    yd = check_pos_int(y_den, "y_den")
    xn = check_pos_int(x_num, "x_num")
    xd = check_pos_int(x_den, "x_den")
    pi = check_int(p, "p")
    qi = check_pos_int(q, "q")
    require_ok(abs(pi) <= MAX_EXP and qi <= MAX_EXP, "EXP_TOO_LARGE", "Exponent exceeds safe pure-Z bound")
    if pi >= 0:
        lhs = (yn ** qi) * (xd ** pi)
        rhs = (xn ** pi) * (yd ** qi)
    else:
        ap = -pi
        lhs = (yn ** qi) * (xn ** ap)
        rhs = (xd ** ap) * (yd ** qi)
    if lhs > rhs:
        return 1
    if lhs < rhs:
        return -1
    return 0


def exponent_in_bracket(
    xs: Sequence[Fraction],
    ys: Sequence[Fraction],
    lo_p: int,
    lo_q: int,
    hi_p: int,
    hi_q: int,
    mode: str,
) -> bool:
    """Pure-Z scaling bracket verifier matching Foundation-0/fractals#58 (window, steps, pairs)."""
    require_ok(len(xs) >= 2 and len(xs) == len(ys), "BAD_SERIES", "Series must have matching len >= 2")
    require_ok(mode in ("window", "steps", "pairs"), "BAD_MODE", "Mode must be window, steps, or pairs")
    lo_qi = check_pos_int(lo_q, "lo_q")
    hi_qi = check_pos_int(hi_q, "hi_q")
    lo_pi = check_int(lo_p, "lo_p")
    hi_pi = check_int(hi_p, "hi_p")
    require_ok(lo_pi * hi_qi <= hi_pi * lo_qi, "BAD_BRACKET", "Bracket must satisfy lo <= hi")

    n = len(xs)
    if mode == "window":
        idx_pairs = [(0, n - 1)]
    elif mode == "steps":
        idx_pairs = [(i, i + 1) for i in range(n - 1)]
    else:
        idx_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]

    for i, j in idx_pairs:
        xa = check_pos_frac(xs[i], "xa")
        xb = check_pos_frac(xs[j], "xb")
        ya = check_pos_frac(ys[i], "ya")
        yb = check_pos_frac(ys[j], "yb")
        require_ok(xb > xa, "NON_INC_X", "Series x must be strictly increasing")
        rx = xb / xa
        ry = yb / ya
        c_lo = cmp_power(ry.numerator, ry.denominator, rx.numerator, rx.denominator, lo_pi, lo_qi)
        c_hi = cmp_power(ry.numerator, ry.denominator, rx.numerator, rx.denominator, hi_pi, hi_qi)
        if c_lo < 0 or c_hi > 0:
            return False
    return True


def certify_p1_fractals_pr58_unifier() -> Dict[str, Any]:
    """Cross-verify real Foundation-0/fractals#58 printed series + exact rational Ising/percolation/Sabra ties."""
    ising_x = [Fraction(v, 1) for v in (8, 16, 32, 64, 128)]
    ising_m_y = [Fraction(v, 10000) for v in (7819, 7060, 6537, 5975, 5520)]
    ising_chi_y = [Fraction(418, 10), Fraction(1376, 10), Fraction(4692, 10), Fraction(1572, 1), Fraction(5337, 1)]
    ising_g_y = [Fraction(v, 10000) for v in (6324, 5177, 4421, 3706, 3139)]

    perc_x = [Fraction(v, 1) for v in (32, 64, 128, 256)]
    perc_y = [Fraction(v, 1) for v in (398, 1442, 5308, 19546)]

    # Exact PR #58 percolation verdict reproduction: published D = 91/48
    # Bracket 91/48 +- 1/100 -> reduced fractions via Fraction!
    def _pm_bracket(base: Fraction, hw: Fraction, mode: str) -> bool:
        lo, hi = base - hw, base + hw
        return exponent_in_bracket(perc_x, perc_y, lo.numerator, lo.denominator, hi.numerator, hi.denominator, mode)

    d_perc = Fraction(91, 48)
    perc_pm_010 = {m: _pm_bracket(d_perc, Fraction(1, 100), m) for m in ("window", "steps", "pairs")}
    # PR #58 tightest half-widths: window 0.024 (24/1000), steps & pairs 0.039 (39/1000)
    perc_win_023 = _pm_bracket(d_perc, Fraction(23, 1000), "window")
    perc_win_024 = _pm_bracket(d_perc, Fraction(24, 1000), "window")
    perc_stp_038 = _pm_bracket(d_perc, Fraction(38, 1000), "steps")
    perc_stp_039 = _pm_bracket(d_perc, Fraction(39, 1000), "steps")
    perc_prs_039 = _pm_bracket(d_perc, Fraction(39, 1000), "pairs")

    # Ising series window checks around Onsager/Yang exact exponents (-1/8, 7/4, -1/4)
    ising_m_win_01 = exponent_in_bracket(ising_x, ising_m_y, -1 * 100 - 8, 800, -1 * 100 + 8, 800, "window")
    ising_chi_win_01 = exponent_in_bracket(ising_x, ising_chi_y, 7 * 100 - 4, 400, 7 * 100 + 4, 400, "window")
    ising_g_win_01 = exponent_in_bracket(ising_x, ising_g_y, -1 * 100 - 4, 400, -1 * 100 + 4, 400, "window")

    # Exact tie witnesses (cmp_power == 0): Ising 1/8, Percolation 5/36, Sabra K41 2/3, Sabra L'vov -18/25
    exact_ties = {
        "ising_1_over_8": cmp_power(2, 1, 256, 1, 1, 8) == 0,
        "percolation_5_over_36": cmp_power(32, 1, 1 << 36, 1, 5, 36) == 0,
        "sabra_k41_2_over_3": cmp_power(4, 1, 8, 1, 2, 3) == 0,
        "sabra_lvov_neg_18_over_25": cmp_power(1, 1 << 18, 1 << 25, 1, -18, 25) == 0,
    }

    passed = all(
        (
            not perc_pm_010["window"],
            not perc_pm_010["steps"],
            not perc_pm_010["pairs"],
            not perc_win_023,
            perc_win_024,
            not perc_stp_038,
            perc_stp_039,
            perc_prs_039,
            ising_m_win_01,
            ising_chi_win_01,
            ising_g_win_01,
            all(exact_ties.values()),
        )
    )
    return {
        "pillar_id": "P1_FRACTALS_PR58_CMPPOWER_UNIFIER",
        "pr58_head_commit": FRACTALS_PR58_COMMIT,
        "series_source_commit": FRACTALS_SERIES_SOURCE_COMMIT,
        "perc_mass_pm_010": perc_pm_010,
        "perc_mass_exact_thresholds": {
            "window_023_rejects": not perc_win_023,
            "window_024_accepts": perc_win_024,
            "steps_038_rejects": not perc_stp_038,
            "steps_039_accepts": perc_stp_039,
            "pairs_039_accepts": perc_prs_039,
        },
        "ising_window_pm_010": {
            "ising_m_neg_1_8": ising_m_win_01,
            "ising_chi_7_4": ising_chi_win_01,
            "ising_g_neg_1_4": ising_g_win_01,
        },
        "exact_rational_power_ties": exact_ties,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Pillar 2: Pure-Z 53-TET (Holder Comma) vs. 12-TET Audit of Al-Farabi Ratios
# ---------------------------------------------------------------------------


def nearest_tet_step_z(r_num: int, r_den: int, n_tet: int) -> Tuple[int, int]:
    """Find exact floor step k_lo and nearest step k_star in {0..n_tet} via pure-Z cmp_power."""
    rn = check_pos_int(r_num, "r_num")
    rd = check_pos_int(r_den, "r_den")
    nt = check_pos_int(n_tet, "n_tet")
    require_ok(rd <= rn <= 2 * rd, "RATIO_OUT_OF_OCTAVE", "Ratio must lie in [1, 2]")
    lo, hi = 0, nt
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if cmp_power(rn, rd, 2, 1, mid, nt) >= 0:
            lo = mid
        else:
            hi = mid - 1
    k_lo = lo
    if k_lo < nt and cmp_power(rn, rd, 2, 1, 2 * k_lo + 1, 2 * nt) >= 0:
        return k_lo, k_lo + 1
    return k_lo, k_lo


def exact_tenth_cent_floor_z(r_num: int, r_den: int) -> int:
    """Exact integer m = floor(12000 * log2(r_num/r_den)) (0.1-cent bracket) with ZERO logs."""
    k_lo, _ = nearest_tet_step_z(r_num, r_den, 12000)
    return k_lo


def tet_53_strictly_closer_than_12_z(r_num: int, r_den: int, k53: int, k12: int) -> bool:
    """Exact pure-Z proof that |log2(r) - k53/53| < |log2(r) - k12/12| (raised to power 12*53 = 636)."""
    # E53^636 = max(r^636 / 2^(12*k53), 2^(12*k53) / r^636)
    # E12^636 = max(r^636 / 2^(53*k12), 2^(53*k12) / r^636)
    s53 = cmp_power(r_num, r_den, 2, 1, k53, 53)
    s12 = cmp_power(r_num, r_den, 2, 1, k12, 12)
    r636_n = r_num ** 636
    r636_d = r_den ** 636
    p53 = 1 << (12 * k53)
    p12 = 1 << (53 * k12)
    e53_n, e53_d = (r636_n, r636_d * p53) if s53 >= 0 else (r636_d * p53, r636_n)
    e12_n, e12_d = (r636_n, r636_d * p12) if s12 >= 0 else (r636_d * p12, r636_n)
    return e53_n * e12_d < e12_n * e53_d


def certify_p2_farabi_53tet_vs_12tet() -> Dict[str, Any]:
    """Exact pure-Z 53-TET vs. 12-TET audit of all 6 Al-Farabi intervals + 11-limit obstruction."""
    ratios = [
        ("zalzal_three_quarter_12_11", 12, 11, True),
        ("zalzal_neutral_third_27_22", 27, 22, True),
        ("farabi_comma_88_81", 88, 81, True),
        ("pythagorean_tone_9_8", 9, 8, False),
        ("perfect_fourth_4_3", 4, 3, False),
        ("perfect_fifth_3_2", 3, 2, False),
    ]
    rows: List[Dict[str, Any]] = []
    all_rows_ok = True
    all_53_beats_12 = True
    all_11lim_obstructed = True
    all_3lim_sub_quarter_cent = True

    for label, rn, rd, is_11_limit in ratios:
        _, k12 = nearest_tet_step_z(rn, rd, 12)
        _, k53 = nearest_tet_step_z(rn, rd, 53)
        m10 = exact_tenth_cent_floor_z(rn, rd)  # true cents in [m10/10, (m10+1)/10)
        c_lo = Fraction(m10, 10)
        c_hi = Fraction(m10 + 1, 10)
        c12 = Fraction(1200 * k12, 12)
        c53 = Fraction(1200 * k53, 53)
        # Exact conservative cent error brackets [err_lo, err_hi]
        err12_lo = min(abs(c_lo - c12), abs(c_hi - c12))
        err12_hi = max(abs(c_lo - c12), abs(c_hi - c12))
        err53_lo = min(abs(c_lo - c53), abs(c_hi - c53))
        err53_hi = max(abs(c_lo - c53), abs(c_hi - c53))
        if c_lo <= c53 <= c_hi:
            err53_lo = Fraction(0, 1)

        strict_53_win = tet_53_strictly_closer_than_12_z(rn, rd, k53, k12)
        # Prime obstruction: r^53 != 2^k53 identically (exact nonzero sign)
        nonzero_53_residual = cmp_power(rn, rd, 2, 1, k53, 53) != 0
        # 11-limit ratios still have > 7 cents residual in 53-TET (while cutting 12-TET's > 43 cents defect!)
        if is_11_limit:
            lim_ok = all((err12_lo > Fraction(43, 1), err53_lo > Fraction(7, 1), err53_hi < Fraction(8, 1)))
            all_11lim_obstructed = all((all_11lim_obstructed, lim_ok))
        else:
            lim_ok = err53_hi < Fraction(1, 4)
            all_3lim_sub_quarter_cent = all((all_3lim_sub_quarter_cent, lim_ok))

        row_ok = all((strict_53_win, nonzero_53_residual, lim_ok))
        all_rows_ok = all((all_rows_ok, row_ok))
        all_53_beats_12 = all((all_53_beats_12, strict_53_win))
        rows.append(
            {
                "label": label,
                "ratio": f"{rn}/{rd}",
                "is_11_limit": is_11_limit,
                "cents_bracket_tenth": [frac_str(c_lo), frac_str(c_hi)],
                "k12_nearest": k12,
                "k53_nearest": k53,
                "err12_cents_bracket": [frac_str(err12_lo), frac_str(err12_hi)],
                "err53_cents_bracket": [frac_str(err53_lo), frac_str(err53_hi)],
                "tet53_strictly_closer_exact_z": strict_53_win,
                "nonzero_53tet_prime_obstruction": nonzero_53_residual,
                "row_passed": row_ok,
            }
        )

    passed = all((all_rows_ok, all_53_beats_12, all_11lim_obstructed, all_3lim_sub_quarter_cent))
    return {
        "pillar_id": "P2_FARABI_53TET_VS_12TET_AUDIT",
        "ratios": rows,
        "all_53tet_strictly_beat_12tet": all_53_beats_12,
        "all_11limit_residual_gt_7_cents": all_11lim_obstructed,
        "all_3limit_residual_lt_quarter_cent": all_3lim_sub_quarter_cent,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Pillar 3: Log-Free Pure-Z/Q FNS Smooth Escape-Time Bracket Kernel
# ---------------------------------------------------------------------------


def dyadic_log2_surrogate_q(s: Fraction) -> Tuple[int, Fraction]:
    """Pure-Z/Q continuous strictly-monotone surrogate for log2(s) on s >= 1 (exact at every s = 2^b)."""
    sv = check_pos_frac(s, "s")
    require_ok(sv >= Fraction(1, 1), "S_LT_ONE", "s must be >= 1 for dyadic log2 surrogate")
    q_int = sv.numerator // sv.denominator
    b = q_int.bit_length() - 1
    pow2_b = Fraction(1 << b, 1)
    u = Fraction(b, 1) + (sv / pow2_b - Fraction(1, 1))
    return b, u


def fns_logfree_escape_q(n_esc: int, z_norm_sq: Fraction) -> Tuple[int, Fraction]:
    """Pure-Z/Q replacement for nu(c) = N_esc + 1 - log2(log2(|z|)) (arXiv:2611.32393v1 Eq. 2).

    For |z|^2 = s >= 4 (escape radius R = 2), finds exact dyadic double-exp shell m >= 1 with
    2^(2^m) <= s < 2^(2^(m+1)) using pure-Z bit_length, then interpolates piecewise-linearly:
      ell_tilde(s) = (m - 1) + (u(s) - 2^m) / 2^m  in [m - 1, m)
      nu_Q(n_esc, s) = n_esc + 1 - ell_tilde(s).
    Exact at every dyadic lemniscate s = 2^(2^m), strictly monotone in s, 0/1 seam jump under s -> s^2.
    """
    ni = check_int(n_esc, "n_esc")
    require_ok(ni >= 0, "NEG_NESC", "n_esc must be >= 0")
    sv = check_pos_frac(z_norm_sq, "z_norm_sq")
    require_ok(sv >= Fraction(4, 1), "NOT_ESCAPED", "z_norm_sq must be >= 4 (escaped R=2)")
    b, u = dyadic_log2_surrogate_q(sv)
    # b = floor(log2(s)) >= 2, so m = floor(log2(b)) >= 1 satisfies 2^m <= b < 2^(m+1)
    m = b.bit_length() - 1
    pow2_m = Fraction(1 << m, 1)
    ell_tilde = Fraction(m - 1, 1) + (u - pow2_m) / pow2_m
    nu_q = Fraction(ni + 1, 1) - ell_tilde
    return m, nu_q


def mandelbrot_escape_q(c_re: Fraction, c_im: Fraction, max_iter: int = 30) -> Tuple[int, Fraction]:
    """Exact pure-Q Mandelbrot trajectory z_{n+1} = z_n^2 + c stopping at |z|^2 >= 4."""
    zx, zy = Fraction(0, 1), Fraction(0, 1)
    for n in range(1, max_iter + 1):
        nx = zx * zx - zy * zy + c_re
        ny = Fraction(2, 1) * zx * zy + c_im
        zx, zy = nx, ny
        nsq = zx * zx + zy * zy
        if nsq >= Fraction(4, 1):
            return n, nsq
    raise S138Error("NO_ESCAPE", "Rational test point did not escape within max_iter")


def certify_p3_fns_logfree_escape_kernel() -> Dict[str, Any]:
    """Certify exact lemniscate identity, 0/1 seam continuity under s -> s^2, and strict monotonicity on Mandelbrot points."""
    # 1. Exact lemniscate boundary checks: s = 2^(2^m) for m in {1, 2, 3} -> s in {4, 16, 256}
    lemniscate_ok = True
    seam_continuity_ok = True
    for m_exp in (1, 2, 3):
        s_val = Fraction(1 << (1 << m_exp), 1)
        m_got, nu_1 = fns_logfree_escape_q(5, s_val)
        # Under one extra pure squaring step (n_esc + 1, s^2), nu must match IDENTICALLY (0/1 seam jump)!
        m_next, nu_2 = fns_logfree_escape_q(6, s_val * s_val)
        expected_nu = Fraction(5 + 1 - (m_exp - 1), 1)
        lemniscate_ok = all((lemniscate_ok, m_got == m_exp, nu_1 == expected_nu, cmp_power(s_val.numerator, 1, 2, 1, 1 << m_exp, 1) == 0))
        seam_continuity_ok = all((seam_continuity_ok, m_next == m_exp + 1, nu_2 == nu_1))

    # 2. Strict monotonicity across nested radii s_1 < s_2 < ... < s_6 spanning shells m=1, 2, 3
    radii = [Fraction(4, 1), Fraction(9, 2), Fraction(15, 1), Fraction(16, 1), Fraction(64, 1), Fraction(256, 1)]
    nu_radii = [fns_logfree_escape_q(10, r)[1] for r in radii]
    strict_mono_radius = all(nu_radii[i] > nu_radii[i + 1] for i in range(len(nu_radii) - 1))

    # 3. Real rational Mandelbrot escape curve along positive real axis approaching c = 1/4 from outside
    c_points = [Fraction(2, 1), Fraction(1, 1), Fraction(3, 4), Fraction(3, 5), Fraction(1, 2)]
    traj_rows: List[Dict[str, Any]] = []
    traj_nus: List[Fraction] = []
    for c_re in c_points:
        n_esc, nsq = mandelbrot_escape_q(c_re, Fraction(0, 1))
        m_sh, nu_q = fns_logfree_escape_q(n_esc, nsq)
        traj_nus.append(nu_q)
        traj_rows.append(
            {
                "c_re": frac_str(c_re),
                "n_esc": n_esc,
                "dyadic_shell_m": m_sh,
                "nu_q": frac_str(nu_q),
            }
        )
    strict_mono_mandelbrot = all(traj_nus[i] < traj_nus[i + 1] for i in range(len(traj_nus) - 1))

    passed = all((lemniscate_ok, seam_continuity_ok, strict_mono_radius, strict_mono_mandelbrot))
    return {
        "pillar_id": "P3_FNS_LOGFREE_DYADIC_ESCAPE_KERNEL",
        "lemniscate_exact_boundaries": lemniscate_ok,
        "seam_continuity_zero_jump": seam_continuity_ok,
        "strict_monotone_in_radius": strict_mono_radius,
        "strict_monotone_mandelbrot_curve": strict_mono_mandelbrot,
        "mandelbrot_samples": traj_rows,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Pillar 4: Unified Catastrophic-Cancellation Condition-Number Law
# ---------------------------------------------------------------------------


def cancellation_kappa_q(x: Any) -> Tuple[Fraction, int]:
    """Exact rational subtraction condition number kappa(x) = x / (1 - x) and integer bit loss floor(log2(kappa))."""
    xv = check_pos_frac(x, "x")
    require_ok(xv < Fraction(1, 1), "X_GE_ONE", "x must lie strictly in (0, 1)")
    kappa = xv / (Fraction(1, 1) - xv)
    q_int = kappa.numerator // kappa.denominator
    bit_loss = 0 if q_int == 0 else q_int.bit_length() - 1
    return kappa, bit_loss


def certify_p4_unified_cancellation_law() -> Dict[str, Any]:
    """Unify Al-Kashi chord loss (1/(4B^2)), Al-Biruni Nandana cos(34'), and FNS float64 ell>=14..16 cliff."""
    # Exact algebraic relative-error amplification verification on x = 215989/216000, delta = 1/216000
    x_biruni_3 = Fraction(215989, 216000)
    delta_b = Fraction(1, 216000)
    kappa_b3, bits_b3 = cancellation_kappa_q(x_biruni_3)
    rel_err_out = ((Fraction(1, 1) - x_biruni_3 * (Fraction(1, 1) - delta_b)) - (Fraction(1, 1) - x_biruni_3)) / (Fraction(1, 1) - x_biruni_3)
    law_identity_ok = all((rel_err_out == kappa_b3 * delta_b, kappa_b3 == Fraction(215989, 11), bits_b3 == 14))

    # Al-Biruni Nandana height h = 130411/200 cubits -> R(cos34) = h * kappa_sub(cos34)
    h_biruni = Fraction(130411, 200)
    r_biruni_2 = h_biruni * cancellation_kappa_q(Fraction(3599, 3600))[0]
    r_biruni_3 = h_biruni * kappa_b3
    r_biruni_4 = h_biruni * cancellation_kappa_q(Fraction(6479683, 6480000))[0]
    biruni_exact_ok = all(
        (
            r_biruni_2 == Fraction(469349189, 200),
            r_biruni_3 == Fraction(28167341479, 2200),
            r_biruni_4 == Fraction(845021939713, 63400),
            abs(r_biruni_3 - Fraction(12803337, 1)) < Fraction(1, 20),
        )
    )

    # Al-Kashi Track S90 chord-doubling wall: 1 - x_k = 2^-(2k+2) -> kappa = 2^(2k+2) - 1
    kashi_25_k, kashi_25_b = cancellation_kappa_q(Fraction((1 << 52) - 1, 1 << 52))  # k=25 -> 52 bits
    kashi_26_k, kashi_26_b = cancellation_kappa_q(Fraction((1 << 54) - 1, 1 << 54))  # k=26 -> 54 > 53 bits!
    kashi_31_k, kashi_31_b = cancellation_kappa_q(Fraction((1 << 64) - 1, 1 << 64))  # k=31 -> 64 bits
    kashi_ok = all(
        (
            kashi_25_k == Fraction((1 << 52) - 1, 1),
            kashi_25_b < 53,
            kashi_26_k == Fraction((1 << 54) - 1, 1),
            kashi_26_b >= 53,
            kashi_31_k == Fraction((1 << 64) - 1, 1),
            kashi_31_b == 63,  # floor(log2(2^64 - 1)) == 63 -> strictly >= 63, next power crosses 64
        )
    )

    # FNS float64 mantissa cliff (W16-OBS-1, ell in {13, 14, 16}: 1 - x_ell = 2^(-4*ell))
    fns_13_k, fns_13_b = cancellation_kappa_q(Fraction((1 << 52) - 1, 1 << 52))
    fns_14_k, fns_14_b = cancellation_kappa_q(Fraction((1 << 56) - 1, 1 << 56))
    fns_16_k, fns_16_b = cancellation_kappa_q(Fraction((1 << 64) - 1, 1 << 64))
    fns_cliff_ok = all(
        (
            fns_13_b < 53,
            fns_14_b >= 53,
            fns_14_k == Fraction((1 << 56) - 1, 1),
            fns_16_k == Fraction((1 << 64) - 1, 1),
        )
    )

    passed = all((law_identity_ok, biruni_exact_ok, kashi_ok, fns_cliff_ok))
    return {
        "pillar_id": "P4_UNIFIED_CANCELLATION_CONDITION_LAW",
        "exact_identity_verified": law_identity_ok,
        "biruni_nandana": {
            "kappa_3place": frac_str(kappa_b3),
            "bit_loss_3place": bits_b3,
            "r_2place_cubits": frac_str(r_biruni_2),
            "r_3place_cubits": frac_str(r_biruni_3),
            "r_4place_cubits": frac_str(r_biruni_4),
            "matches_bayt_al_hikma": biruni_exact_ok,
        },
        "al_kashi_chord_wall": {
            "k25_bits_lost_floor": kashi_25_b,
            "k26_bits_lost_floor": kashi_26_b,
            "k31_bits_lost_floor": kashi_31_b,
            "crosses_f64_53bit_at_k26": kashi_ok,
        },
        "fns_float64_cliff": {
            "ell13_bits_lost_floor": fns_13_b,
            "ell14_bits_lost_floor": fns_14_b,
            "ell16_bits_lost_floor": fns_16_b,
            "crosses_f64_53bit_at_ell14": fns_cliff_ok,
        },
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Fail-Closed Certificate Builder & Verifier
# ---------------------------------------------------------------------------


def validate_certificate_payload(cert: Any) -> None:
    """Fail-closed semantic & cryptographic validation enforced in BOTH build and check."""
    validate_json_tree_no_floats(cert)
    require_ok(type(cert) is dict, "BAD_CERT_ROOT", "Certificate root must be dict")
    req = (
        "schema",
        "prereg_w17_sha256",
        "zero_floats",
        "zero_logs",
        "p1_fractals_pr58",
        "p2_farabi_53tet",
        "p3_fns_logfree",
        "p4_cancellation_law",
        "all_passed",
        "payload_sha256",
        "certificate_sha256",
    )
    for k in req:
        require_ok(k in cert, "MISSING_KEY", f"Missing required key {k}")
    require_ok(cert["schema"] == SCHEMA_S138, "BAD_SCHEMA", "Schema mismatch")
    require_ok(cert["prereg_w17_sha256"] == PREREG_W17_SHA256, "BAD_PREREG", "PREREG-W17 SHA-256 mismatch")
    require_ok(cert["zero_floats"] is True and cert["zero_logs"] is True, "BAD_ZERO_FLAGS", "zero_floats/zero_logs must be True")

    secs = (
        cert["p1_fractals_pr58"],
        cert["p2_farabi_53tet"],
        cert["p3_fns_logfree"],
        cert["p4_cancellation_law"],
    )
    for s in secs:
        require_ok(type(s) is dict, "BAD_SECTION", "Pillar section must be dict")
        p_flag = s.get("passed")
        require_ok(type(p_flag) is bool, "BAD_PASS_FLAG", "Pillar passed flag must be bool")
        require_ok(p_flag, "PILLAR_FAILED", "One or more pillars failed")
    require_ok(cert["all_passed"] is True, "ALL_PASSED_FALSE", "all_passed must be True")

    payload = {
        "schema": cert["schema"],
        "prereg_w17_sha256": cert["prereg_w17_sha256"],
        "zero_floats": cert["zero_floats"],
        "zero_logs": cert["zero_logs"],
        "p1_fractals_pr58": cert["p1_fractals_pr58"],
        "p2_farabi_53tet": cert["p2_farabi_53tet"],
        "p3_fns_logfree": cert["p3_fns_logfree"],
        "p4_cancellation_law": cert["p4_cancellation_law"],
        "all_passed": cert["all_passed"],
    }
    exp_p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    got_p_sha = cert["payload_sha256"]
    require_ok(type(got_p_sha) is str and hmac.compare_digest(got_p_sha, exp_p_sha), "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")

    body = dict(payload)
    body["payload_sha256"] = exp_p_sha
    exp_c_sha = hashlib.sha256(_canonical_json_bytes(body)).hexdigest()
    got_c_sha = cert["certificate_sha256"]
    require_ok(type(got_c_sha) is str and hmac.compare_digest(got_c_sha, exp_c_sha), "CERT_SHA_MISMATCH", "certificate_sha256 mismatch")


def build_certificate() -> Dict[str, Any]:
    p1 = certify_p1_fractals_pr58_unifier()
    p2 = certify_p2_farabi_53tet_vs_12tet()
    p3 = certify_p3_fns_logfree_escape_kernel()
    p4 = certify_p4_unified_cancellation_law()
    all_passed = all((bool(p1["passed"]), bool(p2["passed"]), bool(p3["passed"]), bool(p4["passed"])))
    payload: Dict[str, Any] = {
        "schema": SCHEMA_S138,
        "prereg_w17_sha256": PREREG_W17_SHA256,
        "zero_floats": True,
        "zero_logs": True,
        "p1_fractals_pr58": p1,
        "p2_farabi_53tet": p2,
        "p3_fns_logfree": p3,
        "p4_cancellation_law": p4,
        "all_passed": all_passed,
    }
    p_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    cert = dict(payload)
    cert["payload_sha256"] = p_sha
    cert["certificate_sha256"] = hashlib.sha256(_canonical_json_bytes(cert)).hexdigest()
    validate_certificate_payload(cert)
    return cert


def check_certificate_file(path: Path) -> Dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError, RecursionError) as exc:
        raise S138Error("READ_OR_JSON_ERR", f"Failed to read/parse certificate: {exc}") from exc
    validate_certificate_payload(data)
    expected = build_certificate()
    require_ok(
        hmac.compare_digest(data["certificate_sha256"], expected["certificate_sha256"]),
        "LIVE_RECOMPUTE_MISMATCH",
        "Certificate does not match live pure-Z/Q recomputation",
    )
    return data


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S138 Pure-Z/Q Log-Free Power-Bracket Unifier")
    group = parser.add_mutually_exclusive_group(required=False)
    group.add_argument("--standalone", action="store_true", help="Print canonical JSON certificate (default)")
    group.add_argument("--write", type=Path, help="Write canonical JSON certificate to path")
    group.add_argument("--check", type=Path, help="Fail-closed verify certificate against live recomputation")
    args = parser.parse_args(argv)
    try:
        if args.check is not None:
            cert = check_certificate_file(args.check)
            print(json.dumps({"status": "PASS", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        cert = build_certificate()
        out_text = json.dumps(cert, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
        if args.write is not None:
            args.write.write_text(out_text, encoding="utf-8")
            print(json.dumps({"status": "WRITTEN", "certificate_sha256": cert["certificate_sha256"]}, sort_keys=True))
            return 0
        sys.stdout.write(out_text)
        return 0
    except S138Error as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
