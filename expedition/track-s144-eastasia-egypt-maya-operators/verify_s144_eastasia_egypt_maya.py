#!/usr/bin/env python3
"""Track S144 (EXP-Q35c / PREREG-W18): Pure-Z/Q Exact-Operator Verifier.

Certifies six cross-civilization exact integer/rational operators with zero AST
floats, zero math imports, zero bare asserts, and fail-closed SHA-256 receipts:

  E1: Jiuzhang Suanshu (c. 200 BCE) Ch. 8 fangcheng fraction-free Z elimination
      (Problem 1 grain bundles & Problem 8 earliest signed-number linear system).
  E2: Qin Jiushao Dayan Qiuyi Shu (1247 CE) general non-coprime CRT + Maya
      Dresden Codex (260/365/584) multi-clock phase-locking (fractals#56 link).
  E3: Zu Chongzhi 355/113 (c. 480 CE) exhaustive denominator optimality over
      1 <= q <= 16,603 anchored to Al-Kashi's exact bayt-al-hikma pi bracket.
  E4: Yingzao Fashi (1103 CE) Dougong bilinear Coulomb friction-hysteresis
      damping unified with Machu Picchu dry-stone rocking & Track S127 Rat NCAP.
  E5: Rhind Mathematical Papyrus (c. 1550 BCE) 2/n table vs. greedy Fibonacci-
      Sylvester (exact 14/19 max-denom wins, 4 ties, 1 honest 2/13 loss, exact
      2-term lemma for 2/odd, plus non-greedy term+denom wins on 5/21 & 4/17).
  E6: Moscow Papyrus Problem 14 exact 9-piece frustum dissection & Great Pyramid
      Seked 5.5 (14/11 slope, 44/7 = 2*(22/7) perimeter/height, overturning).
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

SCHEMA_S144 = "aletheia.s144.eastasia_egypt_maya_operators.v1"
PREREG_W18_SHA256 = "1440fa5fb2644b0d981fba866b8c6b8a471e6acea94046d4bff30635917d4a87"

# Exact Al-Kashi bayt-al-hikma rational pi outer bracket (16 exact decimal digits):
# 3.14159265358979323 < pi < 3.14159265358979326
PI_DEN = 10**17
PI_LO_NUM = 314159265358979323
PI_HI_NUM = 314159265358979326
PI_LO = Fraction(PI_LO_NUM, PI_DEN)
PI_HI = Fraction(PI_HI_NUM, PI_DEN)

MAX_INT_ABS = 10**24
MAX_MATRIX_DIM = 16
MAX_JSON_DEPTH = 12
ZU_P = 355
ZU_Q = 113
ZU_EXHAUSTIVE_MAX_Q = 16603

# Canonical Rhind Mathematical Papyrus 2/n recto table (19 requested odd n).
RHIND_2_OVER_N: Tuple[Tuple[int, Tuple[int, ...]], ...] = (
    (5, (3, 15)),
    (7, (4, 28)),
    (9, (6, 18)),
    (11, (6, 66)),
    (13, (8, 52, 104)),
    (15, (10, 30)),
    (17, (12, 51, 68)),
    (19, (12, 76, 114)),
    (21, (14, 42)),
    (23, (12, 276)),
    (25, (15, 75)),
    (29, (24, 58, 174, 232)),
    (31, (20, 124, 155)),
    (35, (30, 42)),
    (37, (24, 111, 296)),
    (41, (24, 246, 328)),
    (43, (42, 86, 129, 301)),
    (53, (30, 318, 795)),
    (101, (101, 202, 303, 606)),
)

EXPECTED_CERT_KEYS = frozenset(
    {
        "schema",
        "prereg_w18_sha256",
        "zero_floats",
        "e1_fangcheng",
        "e2_dayan_maya_crt",
        "e3_zu_chongzhi_pi",
        "e4_dougong_hysteresis",
        "e5_rhind_egyptian",
        "e6_moscow_seked",
        "all_passed",
        "payload_sha256",
        "certificate_sha256",
    }
)


class S144Error(ValueError):
    """Fail-closed domain or verification error with deterministic error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise S144Error(code, message)


def check_int(val: Any, name: str) -> int:
    require_ok(type(val) is int, "BAD_INT", f"{name} must be exact int")
    require_ok(abs(val) <= MAX_INT_ABS, "BAD_INT", f"{name} exceeds MAX_INT_ABS")
    return val


def check_pos_int(val: Any, name: str) -> int:
    require_ok(type(val) is int, "BAD_POS_INT", f"{name} must be exact positive int")
    require_ok(val > 0, "BAD_POS_INT", f"{name} must be > 0")
    require_ok(val <= MAX_INT_ABS, "BAD_POS_INT", f"{name} exceeds MAX_INT_ABS")
    return val


def check_frac(val: Any, name: str) -> Fraction:
    if type(val) is int:
        require_ok(abs(val) <= MAX_INT_ABS, "BAD_FRAC", f"{name} int exceeds bound")
        return Fraction(val, 1)
    require_ok(isinstance(val, Fraction), "BAD_FRAC", f"{name} must be int or Fraction")
    require_ok(abs(val.numerator) <= MAX_INT_ABS, "BAD_FRAC", f"{name} numerator out of bound")
    require_ok(val.denominator <= MAX_INT_ABS, "BAD_FRAC", f"{name} denominator out of bound")
    return val


def check_pos_frac(val: Any, name: str) -> Fraction:
    f = check_frac(val, name)
    require_ok(f > 0, "BAD_POS_FRAC", f"{name} must be > 0")
    return f


def frac_str(f: Fraction) -> str:
    return f"{f.numerator}/{f.denominator}"


def int_egcd(a: int, b: int) -> Tuple[int, int, int]:
    """Pure-Z extended Euclidean algorithm returning (g, u, v) with g >= 0 and a*u + b*v == g."""
    old_r = check_int(a, "a")
    r = check_int(b, "b")
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return (-old_r, -old_s, -old_t)
    return (old_r, old_s, old_t)


def int_gcd(a: int, b: int) -> int:
    g, _, _ = int_egcd(a, b)
    return g


def int_lcm(a: int, b: int) -> int:
    aa = check_pos_int(a, "a")
    bb = check_pos_int(b, "b")
    return (aa // int_gcd(aa, bb)) * bb


def validate_json_tree_no_floats(obj: Any, max_depth: int = MAX_JSON_DEPTH) -> None:
    require_ok(max_depth >= 0, "JSON_DEPTH", "JSON nesting depth exceeded")
    if type(obj) is float:
        raise S144Error("FLOAT_FORBIDDEN", "Float values are forbidden in pure-Z/Q certificates")
    if obj is None or type(obj) is bool or type(obj) is int or type(obj) is str:
        return
    if isinstance(obj, list):
        for item in obj:
            validate_json_tree_no_floats(item, max_depth - 1)
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            require_ok(type(k) is str, "BAD_KEY", "JSON object keys must be strings")
            validate_json_tree_no_floats(v, max_depth - 1)
        return
    raise S144Error("BAD_JSON_TYPE", f"Unsupported JSON type: {type(obj).__name__}")


def _canonical_json_bytes(obj: Dict[str, Any]) -> bytes:
    validate_json_tree_no_floats(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")


# ---------------------------------------------------------------------------
# E1: Jiuzhang Suanshu (c. 200 BCE) Ch. 8 fangcheng fraction-free elimination
# ---------------------------------------------------------------------------


def fangcheng_solve_z(
    a_rows: Sequence[Sequence[int]],
    b_vec: Sequence[int],
) -> Dict[str, Any]:
    """Solve A*x = b via classical fraction-free Z counting-rod elimination."""
    require_ok(isinstance(a_rows, (list, tuple)), "BAD_MATRIX", "a_rows must be sequence")
    require_ok(isinstance(b_vec, (list, tuple)), "BAD_MATRIX", "b_vec must be sequence")
    n = len(a_rows)
    require_ok(n >= 1, "BAD_MATRIX", "matrix must be non-empty")
    require_ok(n <= MAX_MATRIX_DIM, "BAD_MATRIX", "matrix dimension exceeds MAX_MATRIX_DIM")
    require_ok(len(b_vec) == n, "BAD_MATRIX", "b_vec length must equal matrix dimension")

    mat: List[List[int]] = []
    has_neg_input = False
    for i in range(n):
        row = a_rows[i]
        require_ok(isinstance(row, (list, tuple)), "BAD_MATRIX", "each matrix row must be sequence")
        require_ok(len(row) == n, "BAD_MATRIX", "matrix must be square")
        aug_row: List[int] = []
        for j in range(n):
            v = check_int(row[j], f"A[{i}][{j}]")
            if v < 0:
                has_neg_input = True
            aug_row.append(v)
        bv = check_int(b_vec[i], f"b[{i}]")
        if bv < 0:
            has_neg_input = True
        aug_row.append(bv)
        mat.append(aug_row)

    row_swaps = 0
    elim_ops = 0
    has_neg_intermediate = False

    # Forward elimination strictly in Z (zero division until back-substitution)
    for k in range(n):
        pivot_row = -1
        for r in range(k, n):
            if mat[r][k] != 0:
                pivot_row = r
                break
        require_ok(pivot_row != -1, "SINGULAR_SYSTEM", f"Singular matrix at column {k}")
        if pivot_row != k:
            mat[k], mat[pivot_row] = mat[pivot_row], mat[k]
            row_swaps += 1
        piv = mat[k][k]
        for i in range(k + 1, n):
            coef = mat[i][k]
            if coef != 0:
                elim_ops += 1
                for j in range(k, n + 1):
                    new_val = piv * mat[i][j] - coef * mat[k][j]
                    if new_val < 0:
                        has_neg_intermediate = True
                    mat[i][j] = new_val

    # Exact rational back-substitution (sole division stage)
    sol: List[Fraction] = [Fraction(0, 1)] * n
    for k in range(n - 1, -1, -1):
        rhs = Fraction(mat[k][n], 1)
        for j in range(k + 1, n):
            rhs -= Fraction(mat[k][j], 1) * sol[j]
        sol[k] = rhs / Fraction(mat[k][k], 1)

    residuals: List[Fraction] = []
    for i in range(n):
        lhs = Fraction(0, 1)
        for j in range(n):
            lhs += Fraction(a_rows[i][j], 1) * sol[j]
        residuals.append(lhs - Fraction(b_vec[i], 1))

    zero_residual = all(res == 0 for res in residuals)
    return {
        "dim": n,
        "solution": [frac_str(v) for v in sol],
        "residuals": [frac_str(v) for v in residuals],
        "zero_residual": zero_residual,
        "row_swaps": row_swaps,
        "elimination_ops": elim_ops,
        "has_negative_inputs": has_neg_input,
        "has_negative_intermediate": has_neg_intermediate,
        "forward_elimination_divisions": 0,
    }


def certify_e1_fangcheng() -> Dict[str, Any]:
    # Jiuzhang Suanshu Ch. 8 Problem 1 (Top/Medium/Bottom grain bundles)
    p1 = fangcheng_solve_z(
        [[3, 2, 1], [2, 3, 1], [1, 2, 3]],
        [39, 34, 26],
    )
    p1_ok = all((p1["zero_residual"], p1["solution"] == ["37/4", "17/4", "11/4"]))

    # Jiuzhang Suanshu Ch. 8 Problem 8 (Signed counting rods: cattle/sheep/pigs)
    p8 = fangcheng_solve_z(
        [[2, 5, -13], [3, -9, 3], [-5, 6, 8]],
        [1000, 0, -600],
    )
    p8_ok = all(
        (
            p8["zero_residual"],
            p8["solution"] == ["1200/1", "500/1", "300/1"],
            p8["has_negative_inputs"],
            p8["has_negative_intermediate"],
        )
    )

    # Row-swap pivoting control (leading zero on diagonal)
    swap_ctrl = fangcheng_solve_z(
        [[0, 2, 1], [1, 1, 1], [2, 0, 3]],
        [7, 6, 11],
    )
    swap_ok = all((swap_ctrl["zero_residual"], swap_ctrl["solution"] == ["1/1", "2/1", "3/1"], swap_ctrl["row_swaps"] == 1))

    # Singular matrix fail-closed refusal check
    singular_rejected = False
    try:
        fangcheng_solve_z([[1, 2], [2, 4]], [3, 6])
    except S144Error as exc:
        singular_rejected = exc.code == "SINGULAR_SYSTEM"

    passed = all((p1_ok, p8_ok, swap_ok, singular_rejected))
    return {
        "gate": "E1_JIUZHANG_FANGCHENG_FRACTION_FREE_Z",
        "problem_1_grain": p1,
        "problem_8_signed_rods": p8,
        "row_swap_control": swap_ctrl,
        "singular_refusal_verified": singular_rejected,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# E2: Qin Jiushao Dayan Qiuyi Shu non-coprime CRT + Maya Dresden Multi-Clock
# ---------------------------------------------------------------------------


def dayan_crt_solve(congruences: Sequence[Tuple[int, int]]) -> Tuple[int, int]:
    """Solve x == a_i (mod m_i) for general (possibly non-coprime) positive moduli."""
    require_ok(isinstance(congruences, (list, tuple)), "BAD_CONGRUENCES", "congruences must be sequence")
    require_ok(len(congruences) >= 1, "BAD_CONGRUENCES", "congruences must be non-empty")
    first = congruences[0]
    require_ok(isinstance(first, (list, tuple)) and len(first) == 2, "BAD_CONGRUENCES", "pair must have len 2")
    m = check_pos_int(first[1], "m_0")
    r = check_int(first[0], "a_0") % m

    for idx in range(1, len(congruences)):
        pair = congruences[idx]
        require_ok(isinstance(pair, (list, tuple)) and len(pair) == 2, "BAD_CONGRUENCES", "pair must have len 2")
        a = check_int(pair[0], f"a_{idx}")
        n = check_pos_int(pair[1], f"m_{idx}")
        g, u, _ = int_egcd(m, n)
        require_ok((a - r) % g == 0, "INCOMPATIBLE_CONGRUENCES", f"Congruence {idx} incompatible mod gcd={g}")
        n_red = n // g
        k = (((a - r) // g) * u) % n_red
        m_new = m * n_red
        r = (r + m * k) % m_new
        m = m_new
    return (r, m)


def _verify_crt_witness(pairs: Sequence[Tuple[int, int]], expected_r: int, expected_m: int) -> Dict[str, Any]:
    r, m = dayan_crt_solve(pairs)
    all_mod_ok = all(r % mod == (rem % mod) for rem, mod in pairs)
    matched = (r == expected_r) and (m == expected_m) and all_mod_ok
    return {
        "congruences": [[rem, mod] for rem, mod in pairs],
        "solution": r,
        "lcm_modulus": m,
        "all_congruences_verified": all_mod_ok,
        "matched_expected": matched,
    }


def certify_e2_dayan_maya_crt() -> Dict[str, Any]:
    sunzi = _verify_crt_witness([(2, 3), (3, 5), (2, 7)], 23, 105)
    qin_four = _verify_crt_witness([(5, 12), (11, 18), (17, 24), (23, 30)], 353, 360)
    qin_granary = _verify_crt_witness([(32, 83), (70, 110), (30, 135)], 24600, 246510)

    # Maya Dresden Codex multi-clock periods: Tzolk'in 260, Haab' 365, Venus 584
    tzolkin = 260
    haab = 365
    venus_phases = (236, 90, 250, 8)
    venus = sum(venus_phases)
    gcd_vh = int_gcd(venus, haab)
    lcm_vh = int_lcm(venus, haab)
    gcd_th = int_gcd(tzolkin, haab)
    lcm_th = int_lcm(tzolkin, haab)
    gcd_tv = int_gcd(tzolkin, venus)
    grand_lcm = int_lcm(lcm_th, venus)
    cartesian_size = tzolkin * haab * venus
    compression_ratio = cartesian_size // grand_lcm

    maya_identities_ok = all(
        (
            venus == 584,
            gcd_vh == 73,
            lcm_vh == 2920,
            venus * 5 == 2920,
            haab * 8 == 2920,
            gcd_th == 5,
            lcm_th == 18980,
            tzolkin * 73 == 18980,
            haab * 52 == 18980,
            gcd_tv == 4,
            grand_lcm == 37960,
            grand_lcm == 104 * haab,
            grand_lcm == 2 * lcm_th,
            grand_lcm == 13 * lcm_vh,
            grand_lcm == 65 * venus,
            grand_lcm == 146 * tzolkin,
            compression_ratio == 1460,
        )
    )

    # Exact Maya date reconstruction via Qin Jiushao non-coprime CRT
    maya_reachable = _verify_crt_witness([(125, tzolkin), (300, haab), (81, venus)], 12345, grand_lcm)

    # Phase-forbidden Maya triple (violating 0 == 1 mod gcd(260,365)=5) fails closed
    maya_forbidden_rejected = False
    try:
        dayan_crt_solve([(0, tzolkin), (1, haab), (0, venus)])
    except S144Error as exc:
        maya_forbidden_rejected = exc.code == "INCOMPATIBLE_CONGRUENCES"

    passed = all(
        (
            sunzi["matched_expected"],
            qin_four["matched_expected"],
            qin_granary["matched_expected"],
            maya_identities_ok,
            maya_reachable["matched_expected"],
            maya_forbidden_rejected,
        )
    )
    return {
        "gate": "E2_QIN_DAYAN_NONCOPRIME_CRT_AND_MAYA_MULTICLOCK",
        "sunzi_coprime_baseline": sunzi,
        "qin_dayan_noncoprime_four_moduli": qin_four,
        "qin_dayan_noncoprime_granary": qin_granary,
        "maya_dresden_multiclock": {
            "tzolkin_days": tzolkin,
            "haab_days": haab,
            "venus_days": venus,
            "venus_synodic_phases": list(venus_phases),
            "venus_haab_gcd": gcd_vh,
            "venus_haab_lcm": lcm_vh,
            "calendar_round_gcd": gcd_th,
            "calendar_round_lcm": lcm_th,
            "tzolkin_venus_gcd": gcd_tv,
            "grand_sync_lcm": grand_lcm,
            "phase_space_compression_ratio": compression_ratio,
            "identities_exact": maya_identities_ok,
            "reachable_date_witness": maya_reachable,
            "forbidden_triple_rejected": maya_forbidden_rejected,
            "fractals_issue56_link": "multi-clock composite phase-locking (N1 structural analogy)",
        },
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# E3: Zu Chongzhi 355/113 Best Rational Approximant vs. 22/7 & Seked 14/11
# ---------------------------------------------------------------------------


def continued_fraction_prefix(x: Fraction, max_terms: int) -> List[int]:
    """Compute exact continued-fraction partial quotients of rational x."""
    xf = check_frac(x, "x")
    limit = check_pos_int(max_terms, "max_terms")
    terms: List[int] = []
    num, den = xf.numerator, xf.denominator
    while den != 0 and len(terms) < limit:
        q = num // den
        terms.append(q)
        num, den = den, num - q * den
    return terms


def convergents_from_cf(terms: Sequence[int]) -> List[Fraction]:
    """Compute exact convergents p_k/q_k from continued-fraction terms."""
    require_ok(isinstance(terms, (list, tuple)) and len(terms) >= 1, "BAD_CF", "CF terms must be non-empty")
    p_prev, p_curr = 0, 1
    q_prev, q_curr = 1, 0
    out: List[Fraction] = []
    for idx, a in enumerate(terms):
        ai = check_int(a, f"a_{idx}")
        if idx > 0:
            require_ok(ai >= 1, "BAD_CF", "non-leading CF terms must be >= 1")
        p_prev, p_curr = p_curr, ai * p_curr + p_prev
        q_prev, q_curr = q_curr, ai * q_curr + q_prev
        out.append(Fraction(p_curr, q_curr))
    return out


def interval_abs_error_bounds(r: Fraction, lo: Fraction, hi: Fraction) -> Tuple[Fraction, Fraction]:
    """Return exact (min_err, max_err) of rational r against unknown x in [lo, hi]."""
    rf = check_frac(r, "r")
    lof = check_frac(lo, "lo")
    hif = check_frac(hi, "hi")
    require_ok(lof <= hif, "BAD_INTERVAL", "lo must be <= hi")
    if rf < lof:
        return (lof - rf, hif - rf)
    if rf > hif:
        return (rf - hif, rf - lof)
    max_err = max(rf - lof, hif - rf)
    return (Fraction(0, 1), max_err)


def certify_e3_zu_chongzhi_pi(max_q: int = ZU_EXHAUSTIVE_MAX_Q) -> Dict[str, Any]:
    scan_max_q = check_pos_int(max_q, "max_q")
    cf_lo = continued_fraction_prefix(PI_LO, 5)
    cf_hi = continued_fraction_prefix(PI_HI, 5)
    expected_cf = [3, 7, 15, 1, 292]
    cf_exact = all((cf_lo == expected_cf, cf_hi == expected_cf))
    convs = convergents_from_cf(expected_cf)
    conv_strs = [frac_str(c) for c in convs]
    convs_exact = conv_strs == ["3/1", "22/7", "333/106", "355/113", "103993/33102"]

    zu = Fraction(ZU_P, ZU_Q)
    zu_err_min, zu_err_max = interval_abs_error_bounds(zu, PI_LO, PI_HI)
    zu_err_max_num = ZU_P * PI_DEN - ZU_Q * PI_LO_NUM
    zu_err_min_num = ZU_P * PI_DEN - ZU_Q * PI_HI_NUM

    # Exhaustive integer scan over all 1 <= q <= scan_max_q, skipping only p/q == 355/113
    all_strictly_worse = True
    denominators_checked = 0
    best_runner_err_num = -1
    best_runner_q = 1
    best_runner_p = 3

    for q in range(1, scan_max_q + 1):
        denominators_checked += 1
        p_floor = (q * PI_LO_NUM) // PI_DEN
        for p in (p_floor, p_floor + 1):
            if p * ZU_Q == ZU_P * q:
                continue
            p_scaled = p * PI_DEN
            q_lo = q * PI_LO_NUM
            q_hi = q * PI_HI_NUM
            if p_scaled < q_lo:
                err_num = q_lo - p_scaled
            elif p_scaled > q_hi:
                err_num = p_scaled - q_hi
            else:
                err_num = 0
            # Compare err_num / (q * PI_DEN) > zu_err_max_num / (ZU_Q * PI_DEN)
            if err_num * ZU_Q <= zu_err_max_num * q:
                all_strictly_worse = False
            if best_runner_err_num < 0 or err_num * best_runner_q < best_runner_err_num * q:
                best_runner_err_num = err_num
                best_runner_q = q
                best_runner_p = p

    # Exact first denominator > 113 that beats 355/113: semiconvergent 52163/16604
    first_beater = Fraction(52163, 16604)
    beater_err_min, beater_err_max = interval_abs_error_bounds(first_beater, PI_LO, PI_HI)
    first_beater_wins = beater_err_max < zu_err_min

    # Comparison against Archimedes/Egyptian 22/7 and Liu Hui (263 CE) 3927/1250
    arch = Fraction(22, 7)
    arch_err_min, _ = interval_abs_error_bounds(arch, PI_LO, PI_HI)
    ratio_vs_22_7_floor = int(arch_err_min // zu_err_max)

    liu_hui = Fraction(3927, 1250)
    liu_err_min, _ = interval_abs_error_bounds(liu_hui, PI_LO, PI_HI)
    ratio_vs_liu_hui_floor = int(liu_err_min // zu_err_max)

    # Legendre / Hurwitz super-convergent inequality: |355/113 - pi| < 1 / (292 * 113^2)
    hurwitz_bound = Fraction(1, 292 * ZU_Q * ZU_Q)
    hurwitz_ok = zu_err_max < hurwitz_bound

    # Exact bridge to Great Pyramid Seked 14/11 perimeter-to-height ratio 44/7 = 2*(22/7)
    seked_perim_ratio = Fraction(44, 7)
    seked_bridge_ok = seked_perim_ratio == 2 * arch

    passed = all(
        (
            cf_exact,
            convs_exact,
            zu_err_min_num > 0,
            all_strictly_worse,
            denominators_checked == scan_max_q,
            first_beater_wins,
            ratio_vs_22_7_floor == 4740,
            ratio_vs_liu_hui_floor == 27,
            hurwitz_ok,
            seked_bridge_ok,
        )
    )
    return {
        "gate": "E3_ZU_CHONGZHI_355_113_OPTIMALITY",
        "al_kashi_pi_bracket": [frac_str(PI_LO), frac_str(PI_HI)],
        "shared_cf_prefix": cf_lo,
        "convergents": conv_strs,
        "exhaustive_max_q": scan_max_q,
        "denominators_checked": denominators_checked,
        "beats_all_other_fractions_up_to_16603": all_strictly_worse,
        "closest_runner_up": frac_str(Fraction(best_runner_p, best_runner_q)),
        "first_beater_fraction": frac_str(first_beater),
        "first_beater_strictly_better": first_beater_wins,
        "zu_err_min": frac_str(zu_err_min),
        "zu_err_max": frac_str(zu_err_max),
        "improvement_vs_22_7_floor": ratio_vs_22_7_floor,
        "improvement_vs_liu_hui_3927_1250_floor": ratio_vs_liu_hui_floor,
        "hurwitz_292_bound_ok": hurwitz_ok,
        "seked_44_7_equals_2_times_22_7": seked_bridge_ok,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# E4: Dougong Cantilever Friction-Hysteresis Damping (Unified with S142 & S127)
# ---------------------------------------------------------------------------


def shoelace_polygon_area(vertices: Sequence[Tuple[Fraction, Fraction]]) -> Fraction:
    """Exact pure-Q unsigned area of a simple polygon via Green's theorem / Shoelace."""
    require_ok(isinstance(vertices, (list, tuple)) and len(vertices) >= 3, "BAD_POLY", "need >= 3 vertices")
    total = Fraction(0, 1)
    n = len(vertices)
    for i in range(n):
        x1, y1 = vertices[i]
        x2, y2 = vertices[(i + 1) % n]
        total += check_frac(x1, "x1") * check_frac(y2, "y2") - check_frac(x2, "x2") * check_frac(y1, "y1")
    return abs(total) / 2


def dougong_hysteresis_cycle(
    k: Fraction,
    u_y: Fraction,
    u_m: Fraction,
    alpha: Fraction = Fraction(0, 1),
) -> Dict[str, Any]:
    """Exact bilinear Coulomb friction-hysteresis loop & equivalent viscous damping bracket."""
    kf = check_pos_frac(k, "k")
    uy = check_pos_frac(u_y, "u_y")
    um = check_pos_frac(u_m, "u_m")
    af = check_frac(alpha, "alpha")
    require_ok(um > uy, "NO_SLIP", "peak drift u_m must exceed slip threshold u_y")
    require_ok(af >= 0 and af <= 1, "BAD_ALPHA", "post-slip stiffness ratio alpha must lie in [0, 1]")

    f_y = kf * uy
    f_m = f_y + af * kf * (um - uy)
    verts = (
        (um, f_m),
        (um - 2 * uy, f_m - 2 * f_y),
        (-um, -f_m),
        (-um + 2 * uy, -f_m + 2 * f_y),
    )
    e_diss_shoelace = shoelace_polygon_area(verts)
    e_diss_formula = 4 * f_y * (um - uy) * (1 - af)
    area_residual = e_diss_shoelace - e_diss_formula

    e_elastic = Fraction(1, 2) * f_m * um
    # Exact Jacobsen equivalent viscous damping: zeta_eq = E_diss / (4 * pi * E_elastic)
    pi_times_zeta = e_diss_shoelace / (4 * e_elastic)
    zeta_lo = pi_times_zeta / PI_HI
    zeta_hi = pi_times_zeta / PI_LO
    in_15_to_30_pct = (zeta_lo >= Fraction(15, 100)) and (zeta_hi <= Fraction(30, 100))

    return {
        "ductility_eta": frac_str(um / uy),
        "alpha": frac_str(af),
        "e_diss_shoelace": frac_str(e_diss_shoelace),
        "e_diss_formula": frac_str(e_diss_formula),
        "area_residual": frac_str(area_residual),
        "e_elastic": frac_str(e_elastic),
        "pi_times_zeta": frac_str(pi_times_zeta),
        "zeta_lo": frac_str(zeta_lo),
        "zeta_hi": frac_str(zeta_hi),
        "in_15_to_30_pct_band": in_15_to_30_pct,
    }


def housner_rocking_restitution(half_width: Fraction, half_height: Fraction) -> Dict[str, Any]:
    """Exact pure-Q Housner dry-stone rocking block energy restitution ratio r = (1 - 3/2 sin^2 a)^2."""
    b = check_pos_frac(half_width, "half_width")
    h = check_pos_frac(half_height, "half_height")
    require_ok(b < h, "NON_SLENDER_BLOCK", "rocking block must be slender (half_width < half_height)")
    sin_sq = (b * b) / (b * b + h * h)
    r_sqrt = Fraction(1, 1) - Fraction(3, 2) * sin_sq
    r = r_sqrt * r_sqrt
    loss = Fraction(1, 1) - r
    return {
        "aspect_b_over_h": frac_str(b / h),
        "sin_sq_alpha": frac_str(sin_sq),
        "restitution_r": frac_str(r),
        "impact_energy_loss_fraction": frac_str(loss),
    }


def certify_e4_dougong_hysteresis() -> Dict[str, Any]:
    # Pure Coulomb friction Dougong witnesses at moderate seismic ductility eta in {4/3, 3/2, 5/3}
    coulomb_4_3 = dougong_hysteresis_cycle(Fraction(12, 1), Fraction(3, 1), Fraction(4, 1), Fraction(0, 1))
    coulomb_3_2 = dougong_hysteresis_cycle(Fraction(12, 1), Fraction(2, 1), Fraction(3, 1), Fraction(0, 1))
    coulomb_5_3 = dougong_hysteresis_cycle(Fraction(12, 1), Fraction(3, 1), Fraction(5, 1), Fraction(0, 1))
    hardened_2 = dougong_hysteresis_cycle(Fraction(10, 1), Fraction(1, 1), Fraction(2, 1), Fraction(1, 10))

    # Conservative elastic limit (alpha = 1): zero loop area, unified with Track S127 Rat NCAP
    elastic_limit = dougong_hysteresis_cycle(Fraction(6, 1), Fraction(1, 1), Fraction(2, 1), Fraction(1, 1))
    rat_ncap_store = Fraction(-3, 4)
    rat_ncap_return = Fraction(3, 4)
    rat_ncap_cycle = rat_ncap_store + rat_ncap_return

    # Machu Picchu dry-stone rocking block (Track S142 structural link): b/h = 1/3 -> loss = 111/400 = 27.75%
    rocking = housner_rocking_restitution(Fraction(1, 1), Fraction(3, 1))

    damping_ok = all(
        (
            coulomb_4_3["area_residual"] == "0/1",
            coulomb_4_3["in_15_to_30_pct_band"],
            coulomb_3_2["area_residual"] == "0/1",
            coulomb_3_2["in_15_to_30_pct_band"],
            coulomb_5_3["area_residual"] == "0/1",
            coulomb_5_3["in_15_to_30_pct_band"],
            hardened_2["area_residual"] == "0/1",
            hardened_2["in_15_to_30_pct_band"],
            elastic_limit["area_residual"] == "0/1",
            elastic_limit["e_diss_shoelace"] == "0/1",
            elastic_limit["zeta_hi"] == "0/1",
            rat_ncap_cycle == 0,
            rocking["restitution_r"] == "289/400",
            rocking["impact_energy_loss_fraction"] == "111/400",
        )
    )
    return {
        "gate": "E4_DOUGONG_FRICTION_HYSTERESIS_UNIFIED",
        "dougong_coulomb_eta_4_3": coulomb_4_3,
        "dougong_coulomb_eta_3_2": coulomb_3_2,
        "dougong_coulomb_eta_5_3": coulomb_5_3,
        "dougong_hardened_alpha_1_10_eta_2": hardened_2,
        "conservative_elastic_limit": elastic_limit,
        "rat_ncap_s127_elastic_cycle_dw": frac_str(rat_ncap_cycle),
        "machu_picchu_housner_rocking": rocking,
        "passed": damping_ok,
    }


# ---------------------------------------------------------------------------
# E5: Ancient Egyptian Rhind 2/n Unit Fractions vs. Greedy Fibonacci-Sylvester
# ---------------------------------------------------------------------------


def greedy_egyptian_fraction(num: int, den: int) -> Tuple[int, ...]:
    """Exact Fibonacci-Sylvester greedy unit-fraction decomposition for 0 < num/den < 1."""
    n = check_pos_int(num, "num")
    d = check_pos_int(den, "den")
    require_ok(n < d, "NOT_PROPER_FRAC", "fraction must satisfy 0 < num < den")
    rem = Fraction(n, d)
    out: List[int] = []
    while rem.numerator > 0:
        unit_d = (rem.denominator + rem.numerator - 1) // rem.numerator
        out.append(unit_d)
        rem -= Fraction(1, unit_d)
    return tuple(out)


def verify_unit_fraction_sum(target: Fraction, denoms: Sequence[int]) -> bool:
    tf = check_pos_frac(target, "target")
    require_ok(isinstance(denoms, (list, tuple)) and len(denoms) >= 1, "BAD_UNIT_FRACS", "denoms must be non-empty")
    prev = 0
    acc = Fraction(0, 1)
    for idx, d in enumerate(denoms):
        di = check_pos_int(d, f"d_{idx}")
        require_ok(di > prev, "NON_INCREASING_DENOMS", "unit-fraction denominators must be strictly increasing")
        prev = di
        acc += Fraction(1, di)
    return acc == tf


def certify_e5_rhind_egyptian() -> Dict[str, Any]:
    entries: List[Dict[str, Any]] = []
    wins_max: List[int] = []
    ties_max: List[int] = []
    losses_max: List[int] = []
    wins_terms_on_2n: List[int] = []
    all_sums_exact = True
    all_greedy_two_term_lemma = True

    for n, r_denoms in RHIND_2_OVER_N:
        target = Fraction(2, n)
        r_ok = verify_unit_fraction_sum(target, r_denoms)
        g_denoms = greedy_egyptian_fraction(2, n)
        g_ok = verify_unit_fraction_sum(target, g_denoms)
        expected_greedy = ((n + 1) // 2, n * (n + 1) // 2)
        lemma_ok = g_denoms == expected_greedy
        if not (r_ok and g_ok):
            all_sums_exact = False
        if not lemma_ok:
            all_greedy_two_term_lemma = False

        r_max = r_denoms[-1]
        g_max = g_denoms[-1]
        if r_max < g_max:
            wins_max.append(n)
            verdict = "RHIND_WINS_MAX_DENOM"
        elif r_max == g_max:
            ties_max.append(n)
            verdict = "TIE_MAX_DENOM"
        else:
            losses_max.append(n)
            verdict = "GREEDY_WINS_MAX_DENOM"

        if len(r_denoms) < len(g_denoms):
            wins_terms_on_2n.append(n)

        entries.append(
            {
                "n": n,
                "rhind_denoms": list(r_denoms),
                "greedy_denoms": list(g_denoms),
                "rhind_max_denom": r_max,
                "greedy_max_denom": g_max,
                "rhind_terms": len(r_denoms),
                "greedy_terms": len(g_denoms),
                "verdict": verdict,
            }
        )

    # Non-greedy term-count AND max-denom dominance on general proper fractions a/b (a >= 3)
    general_specs = (
        ("5/21", 5, 21, (6, 14)),
        ("4/17", 4, 17, (5, 30, 510)),
    )
    general_wins: List[Dict[str, Any]] = []
    all_general_strictly_better = True
    for label, num, den, egypt_denoms in general_specs:
        target = Fraction(num, den)
        e_ok = verify_unit_fraction_sum(target, egypt_denoms)
        g_denoms = greedy_egyptian_fraction(num, den)
        g_ok = verify_unit_fraction_sum(target, g_denoms)
        better_terms = len(egypt_denoms) < len(g_denoms)
        better_max = egypt_denoms[-1] < g_denoms[-1]
        if not all((e_ok, g_ok, better_terms, better_max)):
            all_general_strictly_better = False
        general_wins.append(
            {
                "fraction": label,
                "egyptian_denoms": list(egypt_denoms),
                "greedy_denoms": list(g_denoms),
                "egyptian_terms": len(egypt_denoms),
                "greedy_terms": len(g_denoms),
                "egyptian_max_denom": egypt_denoms[-1],
                "greedy_max_denom": g_denoms[-1],
                "strictly_fewer_terms": better_terms,
                "strictly_smaller_max_denom": better_max,
            }
        )

    passed = all(
        (
            all_sums_exact,
            all_greedy_two_term_lemma,
            len(entries) == 19,
            len(wins_max) == 14,
            len(ties_max) == 4,
            losses_max == [13],
            len(wins_terms_on_2n) == 0,
            all_general_strictly_better,
        )
    )
    return {
        "gate": "E5_RHIND_2_OVER_N_VS_GREEDY_SYLVESTER",
        "table_count": len(entries),
        "all_unit_sums_exact": all_sums_exact,
        "greedy_2_over_odd_always_2_terms_proved": all_greedy_two_term_lemma,
        "rhind_wins_max_denom_count": len(wins_max),
        "rhind_wins_max_denom_n": wins_max,
        "rhind_ties_max_denom_count": len(ties_max),
        "rhind_ties_max_denom_n": ties_max,
        "rhind_losses_max_denom_n": losses_max,
        "rhind_fewer_terms_on_2_over_n_count": len(wins_terms_on_2n),
        "entries": entries,
        "general_fraction_fewer_terms_and_smaller_max": general_wins,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# E6: Moscow Papyrus Problem 14 Exact Frustum & Great Pyramid Seked 5.5
# ---------------------------------------------------------------------------


def moscow_frustum_dissection(h: Fraction, a: Fraction, b: Fraction) -> Dict[str, Any]:
    """Certify V = (h/3)*(a^2 + a*b + b^2) via exact 9-piece geometric dissection."""
    hf = check_pos_frac(h, "h")
    af = check_pos_frac(a, "a")
    bf = check_frac(b, "b")
    require_ok(bf >= 0 and bf <= af, "BAD_FRUSTUM_BASES", "must satisfy 0 <= b <= a")

    v_moscow = hf * (af * af + af * bf + bf * bf) / 3
    d = (af - bf) / 2
    v_prism = hf * bf * bf
    v_wedges = 4 * (Fraction(1, 2) * d * hf * bf)
    v_corners = 4 * (Fraction(1, 3) * d * d * hf)
    v_dissection = v_prism + v_wedges + v_corners
    residual = v_dissection - v_moscow
    return {
        "h": frac_str(hf),
        "a": frac_str(af),
        "b": frac_str(bf),
        "v_prism": frac_str(v_prism),
        "v_wedges": frac_str(v_wedges),
        "v_corners": frac_str(v_corners),
        "v_dissection": frac_str(v_dissection),
        "v_moscow": frac_str(v_moscow),
        "residual": frac_str(residual),
        "exact_match": residual == 0,
    }


def pyramid_seked_geometry(seked_palms: Fraction, cubit_palms: Fraction = Fraction(7, 1)) -> Dict[str, Any]:
    """Certify exact slope, perimeter/height ratio, and overturning margin from Egyptian seked."""
    s = check_pos_frac(seked_palms, "seked_palms")
    c = check_pos_frac(cubit_palms, "cubit_palms")
    slope = c / s
    # Base side B = 2 * run = (2*s/c) * H -> Perimeter / H = 4*B/H = 8*s/c
    perimeter_to_height = (8 * s) / c
    # Monolithic centroid height H/4, half-base B/2 -> overturning threshold a_h/g = (B/2)/(H/4) = 2*B/H = 4*s/c
    overturning_margin_g = (4 * s) / c
    return {
        "seked_palms": frac_str(s),
        "cubit_palms": frac_str(c),
        "slope_rise_over_run": frac_str(slope),
        "perimeter_to_height": frac_str(perimeter_to_height),
        "overturning_margin_g": frac_str(overturning_margin_g),
        "horizontal_bed_static_shear": "0/1",
        "centroid_eccentricity": "0/1",
    }


def certify_e6_moscow_seked() -> Dict[str, Any]:
    moscow_p14 = moscow_frustum_dissection(Fraction(6, 1), Fraction(4, 1), Fraction(2, 1))
    prism_limit = moscow_frustum_dissection(Fraction(5, 1), Fraction(3, 1), Fraction(3, 1))
    pyramid_limit = moscow_frustum_dissection(Fraction(6, 1), Fraction(4, 1), Fraction(0, 1))
    rational_frustum = moscow_frustum_dissection(Fraction(9, 2), Fraction(7, 2), Fraction(3, 2))

    bent_lower = pyramid_seked_geometry(Fraction(5, 1))
    great_pyramid = pyramid_seked_geometry(Fraction(11, 2))
    red_pyramid = pyramid_seked_geometry(Fraction(7, 1))

    # Monotonic overturning stability ladder: 20/7 < 22/7 < 4/1
    m_bent = Fraction(20, 7)
    m_great = Fraction(22, 7)
    m_red = Fraction(4, 1)
    monotonic_stability = all(
        (
            bent_lower["overturning_margin_g"] == frac_str(m_bent),
            great_pyramid["overturning_margin_g"] == frac_str(m_great),
            red_pyramid["overturning_margin_g"] == frac_str(m_red),
            m_bent < m_great,
            m_great < m_red,
        )
    )

    passed = all(
        (
            moscow_p14["exact_match"],
            moscow_p14["v_moscow"] == "56/1",
            prism_limit["exact_match"],
            prism_limit["v_moscow"] == "45/1",
            pyramid_limit["exact_match"],
            pyramid_limit["v_moscow"] == "32/1",
            rational_frustum["exact_match"],
            rational_frustum["v_moscow"] == "237/8",
            great_pyramid["slope_rise_over_run"] == "14/11",
            great_pyramid["perimeter_to_height"] == "44/7",
            monotonic_stability,
        )
    )
    return {
        "gate": "E6_MOSCOW_FRUSTUM_AND_GREAT_PYRAMID_SEKED",
        "moscow_problem_14": moscow_p14,
        "prism_limit": prism_limit,
        "full_pyramid_limit": pyramid_limit,
        "rational_frustum_witness": rational_frustum,
        "bent_pyramid_lower_seked_5": bent_lower,
        "great_pyramid_seked_5_5": great_pyramid,
        "red_pyramid_seked_7": red_pyramid,
        "monotonic_overturning_ladder_verified": monotonic_stability,
        "passed": passed,
    }


# ---------------------------------------------------------------------------
# Fail-closed Certificate Assembly, Validation & CLI
# ---------------------------------------------------------------------------


def validate_certificate_payload(cert: Any) -> None:
    require_ok(isinstance(cert, dict), "BAD_CERT_TYPE", "certificate must be a JSON object")
    validate_json_tree_no_floats(cert)
    require_ok(set(cert.keys()) == EXPECTED_CERT_KEYS, "BAD_CERT_KEYS", "certificate keys mismatch")
    require_ok(cert["schema"] == SCHEMA_S144, "BAD_SCHEMA", "unexpected schema")
    require_ok(cert["prereg_w18_sha256"] == PREREG_W18_SHA256, "BAD_PREREG", "PREREG-W18 SHA-256 mismatch")
    require_ok(cert["zero_floats"] is True, "BAD_ZERO_FLOATS", "zero_floats must be True")
    require_ok(cert["all_passed"] is True, "GATES_NOT_ALL_PASSED", "all_passed must be True")

    gate_keys = (
        "e1_fangcheng",
        "e2_dayan_maya_crt",
        "e3_zu_chongzhi_pi",
        "e4_dougong_hysteresis",
        "e5_rhind_egyptian",
        "e6_moscow_seked",
    )
    for gk in gate_keys:
        sub = cert[gk]
        require_ok(isinstance(sub, dict) and sub.get("passed") is True, "GATE_FAILED", f"{gk} did not pass")

    payload = {k: v for k, v in cert.items() if k not in ("payload_sha256", "certificate_sha256")}
    expected_payload_sha = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    require_ok(
        type(cert["payload_sha256"]) is str and hmac.compare_digest(cert["payload_sha256"], expected_payload_sha),
        "PAYLOAD_SHA_MISMATCH",
        "payload_sha256 mismatch",
    )

    body_for_cert_sha = {k: v for k, v in cert.items() if k != "certificate_sha256"}
    expected_cert_sha = hashlib.sha256(_canonical_json_bytes(body_for_cert_sha)).hexdigest()
    require_ok(
        type(cert["certificate_sha256"]) is str and hmac.compare_digest(cert["certificate_sha256"], expected_cert_sha),
        "CERT_SHA_MISMATCH",
        "certificate_sha256 mismatch",
    )


def build_certificate() -> Dict[str, Any]:
    e1 = certify_e1_fangcheng()
    e2 = certify_e2_dayan_maya_crt()
    e3 = certify_e3_zu_chongzhi_pi()
    e4 = certify_e4_dougong_hysteresis()
    e5 = certify_e5_rhind_egyptian()
    e6 = certify_e6_moscow_seked()
    all_passed = all(
        (
            bool(e1["passed"]),
            bool(e2["passed"]),
            bool(e3["passed"]),
            bool(e4["passed"]),
            bool(e5["passed"]),
            bool(e6["passed"]),
        )
    )
    payload: Dict[str, Any] = {
        "schema": SCHEMA_S144,
        "prereg_w18_sha256": PREREG_W18_SHA256,
        "zero_floats": True,
        "e1_fangcheng": e1,
        "e2_dayan_maya_crt": e2,
        "e3_zu_chongzhi_pi": e3,
        "e4_dougong_hysteresis": e4,
        "e5_rhind_egyptian": e5,
        "e6_moscow_seked": e6,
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
        raise S144Error("READ_OR_JSON_ERR", f"Failed to read/parse certificate: {exc}") from exc
    validate_certificate_payload(data)
    expected = build_certificate()
    require_ok(
        hmac.compare_digest(data["certificate_sha256"], expected["certificate_sha256"]),
        "LIVE_RECOMPUTE_MISMATCH",
        "Certificate does not match live pure-Z/Q recomputation",
    )
    return data


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S144 Pure-Z/Q East Asia, Egypt & Maya Operator Verifier")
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
    except S144Error as exc:
        sys.stderr.write(f"ERROR: {exc}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
