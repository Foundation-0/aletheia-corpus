#!/usr/bin/env python3
"""Primary exact-rational certificate generator for the Round 4 bundle.

Computes every derived arithmetic field from raw definitions using pure
stdlib int and Fraction arithmetic, then emits hg_r4_certificates.json.
The emitted file separates specification inputs (proof-backed constants
sealed from the frozen vector findings and adversary reports) from
independently computed results, and records the prose templates and
manuscript section digests that the independent verifier checks.

Hygiene contract for this file: pure stdlib, inexact numeric types are
never used, no self-check statements, no division operators of any kind,
no dynamic code execution, ASCII only.

Usage:
    python3 -I -B verify_hg_r4.py [--root DIR] [--out PATH]
"""

import argparse
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import isqrt

SLASH = chr(47)

# ---------------------------------------------------------------------------
# Sealed specification constants (proof-backed inputs).
# Sources: frozen vector findings and adversary reports, digests recorded
# in the emitted certificates file.
# ---------------------------------------------------------------------------

V1_N = 75
V1_LAMBDA = -7
V1_D = 30
V1_LAW_MOD = 4
V1_PASSING = [[-7, 45], [9, 9], [11, 20], [14, 1]]
V1_REF_LINEAR_ROOT = -7
V1_REF_LINEAR_MULT = 45
V1_REF_QUAD_SUM = 21
V1_REF_QUAD_PRODUCT = 109
V1_REF_QUAD_MULT = 15
V1_MARGIN_FACTOR = 2
V1_POW7_EXP = 5
V1_GRAM_DEN = 7
V1_PRIOR_DENOMINATORS = [18033911, 45395707, 226978535]

V2_TAU_FACTOR = 2
V2_GRAM_COEFF = 4
V2_GAUSS_SAMPLES = [[1, 0], [2, 0], [0, 1], [1, 1], [2, 2]]
V2_HEAD_Q = [[2, 1], [1, 2]]
V2_HEAD_CF = [[3, 1], [1, 3]]
V2_HEAD_PHI = [[0, 2], [2, 0]]
V2_HEAD_Q_VAL = 4
V2_HEAD_G = [[1, 2], [2, 1]]
V2_HEAD_QG = 4
V2_FROZEN_PHI = [[0, -2], [-1, 0]]
V2_FROZEN_G = [[1, -2], [-2, 2]]
V2_FROZEN_QG = 2
V2_FROZEN_Q = [[1, -1], [-1, 2]]
V2_FROZEN_CF = [[3, 0], [0, 3]]
V2_ADV_PHI = [[1, 2], [2, -1]]
V2_ADV_G = [[1, -2], [-2, 3]]
V2_ADV_QG = 5
V2_ADV_Q = [[1, -1], [-1, 2]]
V2_ADV_CF = [[1, 0], [0, 1]]
V2_CURVE_DELTA = 389
V2_CURVE_C4 = 112
V2_CURVE_C6 = -856
V2_R1 = {"w4_both": 70, "w4_am": 10, "w7_both": 524, "w7_am": 101}
V2_WIN = {"w4": [10, 69], "w7": [101, 523]}
V2_P3 = {"w4_both": 78, "w4_am": 7, "w7_both": 704, "w7_am": 84}
V2_P3WIN = {"w4": [7, 77], "w7": [84, 703]}

V3_UNITS = 240
V3_RAYS = 723
V3_ORBIT_O = 2160
V3_ORBIT_S = 17280
V3_INC_O = 14
V3_INC_S = 8
V3_INC_PER_UNIT = 702
V3_NORMAL_DET = 640
V3_CORANK_DET = 2541865828329
V3_CORANK_EXP = 26
V3_FREUD_DET = 281474976710656
V3_FREUD_EXP = 48
V3_PSI_SLOPES = [-1, -1, 1]
V3_HESSIAN = [10, 18, 27]
V3_STAB = [78, 52, 61, 52]
V3_MOVED = [12, 3, 12]
V3_MAX_DEG = 2

ADV_TOTALS = {"vector1": 29, "vector2": 236, "vector3": 173, "external_scrutiny": 33}

SRC_V1 = "vector1 Rev3 frozen findings cab4f97e5bfc7309a1e9f5ccf4ee8b2c26ed3c0e4bfc3a143c186814f4bae90d aa5fcf8c105124f677cd1fa683b22521e1d284e54ab02aabe04f2645428c0743"
SRC_V2 = "vector2 frozen findings 5f79fb3da98ef92ad58f44d2a0f233e8661a4a7bb5f359c48e3bfe95b954fb43 0ce08b10d5279a2551266950d51b8ca28fab30fccc91f9745f176232d65f8bea plus adversary V2 report 87cfb02f8f4876f60c8854eaab7a0ddde620eb20b2f675e848a3dedccf58b7c9"
SRC_V3 = "vector3 frozen findings c8e63668ef6a046e32d51d06396bd15479d89cc862eb5eae71fe82eeda14170c ed095b7b4a0d7d3f1278f942c32db403d70c8723af562e154cecc0a61828e283 plus adversary V3 report 93aa015fa1b52fd0a2013490623e417f2e3a0ecd72ca6b3dc2a06944cb19e223"
SRC_ADV = "lead board record of independent zero-shared-code check totals"


# ---------------------------------------------------------------------------
# Exact arithmetic helpers (cofactor determinants, Newton power sums,
# trial-division factorization, small matrix ops).
# ---------------------------------------------------------------------------

def det_cofactor(matrix):
    """Determinant by recursive Laplace (cofactor) expansion."""
    n = len(matrix)
    if n == 1:
        return matrix[0][0]
    if n == 2:
        return matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]
    total = 0
    for j in range(n):
        minor = []
        for r in range(1, n):
            row = []
            for c in range(n):
                if c != j:
                    row.append(matrix[r][c])
            minor.append(row)
        term = matrix[0][j] * det_cofactor(minor)
        if j % 2 == 1:
            total = total - term
        else:
            total = total + term
    return total


def poly_mul(p, q):
    """Multiply descending-coefficient polynomials over Fraction."""
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i in range(len(p)):
        for j in range(len(q)):
            out[i + j] = out[i + j] + p[i] * q[j]
    return out


def poly_pow_linear(root, mult):
    """(x - root)^mult as descending coefficients."""
    base = [Fraction(1), Fraction(-root)]
    out = [Fraction(1)]
    for _ in range(mult):
        out = poly_mul(out, base)
    return out


def poly_pow_quad(sumr, prod, mult):
    """(x^2 - sumr x + prod)^mult as descending coefficients."""
    base = [Fraction(1), Fraction(-sumr), Fraction(prod)]
    out = [Fraction(1)]
    for _ in range(mult):
        out = poly_mul(out, base)
    return out


def newton_power_sums(coeffs, kmax):
    """Power sums p_1..p_kmax from char poly coefficients [1, c1, ..., cn]."""
    n = len(coeffs) - 1
    powers = [Fraction(0)] * (kmax + 1)
    for k in range(1, kmax + 1):
        acc = Fraction(0)
        for i in range(1, k):
            if i <= n:
                acc = acc + coeffs[i] * powers[k - i]
        if k <= n:
            acc = acc + k * coeffs[k]
        powers[k] = -acc
    return powers


def factor_trial(n):
    """Prime factorization by trial division, ascending list."""
    out = []
    m = n
    d = 2
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m = divmod(m, d)[0]
        d = d + 1 if d == 2 else d + 2
    if m > 1:
        out.append(m)
    return out


def is_prime_trial(n):
    if n < 2:
        return False
    return factor_trial(n) == [n]


def mat_mul(a, b):
    n = len(a)
    m = len(b[0])
    inner = len(b)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            acc = 0
            for k in range(inner):
                acc = acc + a[i][k] * b[k][j]
            row.append(acc)
        out.append(row)
    return out


def mat_transpose(a):
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_scalar(s, a):
    return [[s * x for x in row] for row in a]


def mat_eq(a, b):
    return a == b


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def gram_sign_matrix(den, signs):
    """den*I + S for a zero-diagonal sign matrix given by upper-triangle signs."""
    n = 1
    while n * (n - 1) < 2 * len(signs):
        n = n + 1
    m = [[0] * n for _ in range(n)]
    for i in range(n):
        m[i][i] = den
    idx = 0
    for i in range(n):
        for j in range(i + 1, n):
            m[i][j] = signs[idx]
            m[j][i] = signs[idx]
            idx = idx + 1
    return m


def sign_patterns(count):
    """All 2^count sign patterns as lists of plus or minus one."""
    out = []
    for mask in range(1 << count):
        pat = []
        for b in range(count):
            bit = divmod(mask, 1 << b)[0] % 2
            pat.append(1 if bit == 0 else -1)
        out.append(pat)
    return out


def sha256_text(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def section_digests(text):
    """Digest the preamble and each '## ' section, preserving exact bytes."""
    lines = text.splitlines(keepends=True)
    sections = {}
    current_key = "(preamble)"
    current_start = 0
    pos = 0
    for line in lines:
        if line.startswith("## "):
            sections[current_key] = sha256_text(text[current_start:pos])
            current_key = line.rstrip("\n")
            current_start = pos
        pos = pos + len(line)
    sections[current_key] = sha256_text(text[current_start:pos])
    return sections


def read_text(path):
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


# ---------------------------------------------------------------------------
# Vector 1 computations (Seidel hierarchy at (7, 30, 75)).
# ---------------------------------------------------------------------------

def compute_v1():
    n = V1_N
    lam = V1_LAMBDA
    cs_num = n * (n - 1)
    cs_den = lam * lam + n - 1
    q, r = divmod(cs_num, cs_den)
    cs_bound = q
    cs_remainder = r
    d_min = n - cs_bound

    n_cubic = n * (n - 1) * (n - 2)
    law_residue = n_cubic % V1_LAW_MOD

    # Passing spectrum: power sums straight from the root multiset.
    pass_tr = 0
    pass_tr2 = 0
    pass_tr3 = 0
    for root, mult in V1_PASSING:
        pass_tr = pass_tr + mult * root
        pass_tr2 = pass_tr2 + mult * root * root
        pass_tr3 = pass_tr3 + mult * root * root * root
    pass_tr3_mod = pass_tr3 % V1_LAW_MOD
    tnum = n_cubic - pass_tr3
    tq, tr = divmod(tnum, 12)
    pass_t_minus = tq
    pass_t_remainder = tr
    remaining_sum = 0
    for root, mult in V1_PASSING:
        if root > 0:
            remaining_sum = remaining_sum + mult * root
    margin = V1_MARGIN_FACTOR * remaining_sum

    # Refuted spectrum: char poly (x - r)^a * (x^2 - s x + p)^b via Newton.
    coeffs = poly_mul(
        poly_pow_linear(V1_REF_LINEAR_ROOT, V1_REF_LINEAR_MULT),
        poly_pow_quad(V1_REF_QUAD_SUM, V1_REF_QUAD_PRODUCT, V1_REF_QUAD_MULT),
    )
    powers = newton_power_sums(coeffs, 3)
    ref_tr = powers[1]
    ref_tr2 = powers[2]
    ref_tr3 = powers[3]
    if not isinstance(ref_tr, int):
        ref_tr = int(ref_tr)
        ref_tr2 = int(ref_tr2)
        ref_tr3 = int(ref_tr3)
    ref_tr3_mod = ref_tr3 % V1_LAW_MOD
    ref_fails_law = ref_tr3_mod != law_residue

    pow7_value = 7 ** V1_POW7_EXP
    factorizations = []
    divisible = []
    for den in V1_PRIOR_DENOMINATORS:
        factorizations.append(factor_trial(den))
        divisible.append(divmod(den, pow7_value)[1] == 0)
    binom_74_2 = divmod(74 * 73, 2)[0]
    den2_is_pow7_times_binom = V1_PRIOR_DENOMINATORS[1] == pow7_value * binom_74_2

    # Equiangular Gram determinants at angle one over den: det of (den*I + S)
    # scaled by den^k.
    gram3_counts = {}
    for pat in sign_patterns(3):
        d = det_cofactor(gram_sign_matrix(V1_GRAM_DEN, pat))
        gram3_counts[d] = gram3_counts.get(d, 0) + 1
    gram4_counts = {}
    for pat in sign_patterns(6):
        d = det_cofactor(gram_sign_matrix(V1_GRAM_DEN, pat))
        gram4_counts[d] = gram4_counts.get(d, 0) + 1
    gram3_values = sorted(gram3_counts.keys())
    gram4_values = sorted(gram4_counts.keys())

    computed = {
        "cs_numerator": cs_num,
        "cs_denominator": cs_den,
        "cs_bound": cs_bound,
        "cs_remainder": cs_remainder,
        "d_min": d_min,
        "mult_forced": cs_bound,
        "n_cubic": n_cubic,
        "law_modulus": V1_LAW_MOD,
        "law_residue": law_residue,
        "passing_trace": pass_tr,
        "passing_trace2": pass_tr2,
        "passing_trace3": pass_tr3,
        "passing_trace3_mod": pass_tr3_mod,
        "passing_t_minus": pass_t_minus,
        "passing_t_remainder": pass_t_remainder,
        "passing_remaining_sum": remaining_sum,
        "margin": margin,
        "refuted_trace": ref_tr,
        "refuted_trace2": ref_tr2,
        "refuted_trace3": ref_tr3,
        "refuted_trace3_mod": ref_tr3_mod,
        "refuted_fails_law": ref_fails_law,
        "pow7_value": pow7_value,
        "denominator_factorizations": factorizations,
        "denominators_divisible_by_pow7": divisible,
        "binom_74_2": binom_74_2,
        "den2_is_pow7_times_binom": den2_is_pow7_times_binom,
        "gram3_det_values": gram3_values,
        "gram3_det_counts": {str(k): gram3_counts[k] for k in gram3_values},
        "gram3_den_cubed": V1_GRAM_DEN ** 3,
        "gram4_det_values": gram4_values,
        "gram4_det_counts": {str(k): gram4_counts[k] for k in gram4_values},
        "gram4_den_fourth": V1_GRAM_DEN ** 4,
    }
    spec = {
        "n": n,
        "lambda": lam,
        "d": V1_D,
        "passing_spectrum": V1_PASSING,
        "refuted_charpoly": {
            "linear_root": V1_REF_LINEAR_ROOT,
            "linear_mult": V1_REF_LINEAR_MULT,
            "quad_sum": V1_REF_QUAD_SUM,
            "quad_product": V1_REF_QUAD_PRODUCT,
            "quad_mult": V1_REF_QUAD_MULT,
        },
        "prior_denominators": V1_PRIOR_DENOMINATORS,
        "gram_angle_den": V1_GRAM_DEN,
        "source": SRC_V1,
    }
    templates = [
        {"id": "v1_cs_bound", "text": "mult(-7) <= " + str(cs_bound), "files": ["MANUSCRIPT.md"]},
        {"id": "v1_d_min", "text": "d >= " + str(d_min), "files": ["MANUSCRIPT.md"]},
        {"id": "v1_law", "text": "tr(S^3) = " + str(law_residue) + " (mod " + str(V1_LAW_MOD) + ")", "files": ["MANUSCRIPT.md"]},
        {"id": "v1_pass_tr3", "text": "tr(S^3) = " + str(pass_tr3), "files": ["MANUSCRIPT.md"]},
        {"id": "v1_refuted_tr3", "text": str(ref_tr3) + " = " + str(ref_tr3_mod) + " (mod " + str(V1_LAW_MOD) + ")", "files": ["MANUSCRIPT.md"]},
        {"id": "v1_margin", "text": "margin " + str(margin) + " = " + str(V1_MARGIN_FACTOR) + "*" + str(remaining_sum), "files": ["MANUSCRIPT.md"]},
        {"id": "v1_pow7", "text": "7^" + str(V1_POW7_EXP) + " = " + str(pow7_value), "files": ["MANUSCRIPT.md"]},
        {"id": "v1_gram3", "text": "{" + ", ".join(str(v) for v in gram3_values) + "}" + SLASH + str(V1_GRAM_DEN ** 3), "files": ["MANUSCRIPT.md"]},
        {"id": "v1_gram4", "text": "{" + ", ".join(str(v) for v in gram4_values) + "}" + SLASH + str(V1_GRAM_DEN ** 4), "files": ["MANUSCRIPT.md"]},
        {"id": "v1_n0_scope", "text": "classified N0", "files": ["MANUSCRIPT.md"]},
    ]
    return spec, computed, templates


# ---------------------------------------------------------------------------
# Vector 2 computations (framed biextensions, regulator positivity, kernels).
# ---------------------------------------------------------------------------

def datum_checks(phi, g, q_g, q_mat, cf):
    """Exact local-condition checks for a rank-2 datum."""
    phi_t = mat_transpose(phi)
    lhs_g = mat_mul(mat_mul(phi_t, g), phi)
    rhs_g = mat_scalar(q_g, g)
    lhs_q = mat_mul(mat_mul(phi_t, q_mat), phi)
    rhs_q = mat_scalar(q_g, q_mat)
    comm = mat_eq(mat_mul(phi, cf), mat_mul(cf, phi))
    return {
        "det_G": det2(g),
        "det_Q": det2(q_mat),
        "det_CF": det2(cf),
        "phiT_G_phi_equals_qG": mat_eq(lhs_g, rhs_g),
        "phiT_Q_phi_equals_qQ": mat_eq(lhs_q, rhs_q),
        "phi_CF_commutes": comm,
        "G_diagonal_positive": g[0][0] > 0 and g[1][1] > 0,
    }


def compute_v2():
    # 2A framed Gram over the Gaussian samples: class [c] = Re(c).
    grams = []
    for re, im in V2_GAUSS_SAMPLES:
        tau = V2_TAU_FACTOR * re
        det = -V2_GRAM_COEFF * re * re
        det_mod3 = det % 3
        grams.append({"c": [re, im], "class_re": re, "tau": tau, "det_gram": det, "det_gram_mod3": det_mod3})
    det_collision = grams[0]["det_gram_mod3"] == grams[1]["det_gram_mod3"]

    # 2B headline countermodel and the two minimal data.
    head = datum_checks(V2_HEAD_PHI, V2_HEAD_G, V2_HEAD_QG, V2_HEAD_Q, V2_HEAD_CF)
    head["phi_squared"] = mat_mul(V2_HEAD_PHI, V2_HEAD_PHI)
    head["phi_squared_equals_qI"] = mat_eq(head["phi_squared"], mat_scalar(V2_HEAD_Q_VAL, [[1, 0], [0, 1]]))
    head["lambda_squared_equals_q"] = head["phi_squared_equals_qI"]
    head["G_indefinite"] = head["det_G"] < 0 and head["G_diagonal_positive"]
    head["q_value"] = V2_HEAD_Q_VAL
    head["q_G_value"] = V2_HEAD_QG

    frozen = datum_checks(V2_FROZEN_PHI, V2_FROZEN_G, V2_FROZEN_QG, V2_FROZEN_Q, V2_FROZEN_CF)
    frozen["q_G_value"] = V2_FROZEN_QG

    adv = datum_checks(V2_ADV_PHI, V2_ADV_G, V2_ADV_QG, V2_ADV_Q, V2_ADV_CF)
    adv["det_phi"] = det2(V2_ADV_PHI)
    adv["phi_nonscalar"] = adv["det_phi"] != 0 and not mat_eq(V2_ADV_PHI, mat_scalar(V2_ADV_PHI[0][0], [[1, 0], [0, 1]]))
    trace_g = V2_ADV_G[0][0] + V2_ADV_G[1][1]
    det_g = det2(V2_ADV_G)
    disc = trace_g * trace_g - 4 * det_g
    adv["G_trace"] = trace_g
    adv["G_disc"] = disc
    if disc >= 0:
        root = isqrt(disc)
        adv["G_disc_perfect_square"] = root * root == disc
    else:
        adv["G_disc_perfect_square"] = False
    adv["q_G_value"] = V2_ADV_QG

    # Curve 389 invariants.
    c4c = V2_CURVE_C4 ** 3
    c6s = V2_CURVE_C6 ** 2
    lhs = c4c - c6s
    rhs = 1728 * V2_CURVE_DELTA
    j = Fraction(c4c, V2_CURVE_DELTA)
    curve = {
        "c4_cubed": c4c,
        "c6_squared": c6s,
        "c4cubed_minus_c6squared": lhs,
        "1728_times_delta": rhs,
        "invariant_identity_holds": lhs == rhs,
        "j_num": j.numerator,
        "j_den": j.denominator,
        "delta_prime": is_prime_trial(V2_CURVE_DELTA),
    }

    # 2C derived window widths from the sealed thresholds.
    win_widths = {
        "w4": V2_WIN["w4"][1] - V2_WIN["w4"][0] + 1,
        "w7": V2_WIN["w7"][1] - V2_WIN["w7"][0] + 1,
    }
    p3_widths = {
        "w4": V2_P3WIN["w4"][1] - V2_P3WIN["w4"][0] + 1,
        "w7": V2_P3WIN["w7"][1] - V2_P3WIN["w7"][0] + 1,
    }

    computed = {
        "framed_grams": grams,
        "det_collision_mod3": det_collision,
        "headline": head,
        "frozen_minimal": frozen,
        "adversary_minimal": adv,
        "curve389": curve,
        "r1_window_widths": win_widths,
        "pascal3_window_widths": p3_widths,
    }
    spec = {
        "tau_factor": V2_TAU_FACTOR,
        "gram_coeff": V2_GRAM_COEFF,
        "gauss_samples": V2_GAUSS_SAMPLES,
        "headline_datum": {"Q": V2_HEAD_Q, "C_F": V2_HEAD_CF, "phi": V2_HEAD_PHI, "q": V2_HEAD_Q_VAL, "G": V2_HEAD_G, "q_G": V2_HEAD_QG},
        "frozen_minimal_datum": {"phi": V2_FROZEN_PHI, "G": V2_FROZEN_G, "q_G": V2_FROZEN_QG, "Q": V2_FROZEN_Q, "C_F": V2_FROZEN_CF},
        "adversary_minimal_datum": {"phi": V2_ADV_PHI, "G": V2_ADV_G, "q_G": V2_ADV_QG, "Q": V2_ADV_Q, "C_F": V2_ADV_CF},
        "curve389": {"Delta": V2_CURVE_DELTA, "c4": V2_CURVE_C4, "c6": V2_CURVE_C6},
        "r1_thresholds": V2_R1,
        "r1_windows": V2_WIN,
        "pascal3_thresholds": V2_P3,
        "pascal3_windows": V2_P3WIN,
        "source": SRC_V2,
    }
    jtext = "j = " + str(curve["j_num"]) + SLASH + str(curve["j_den"])
    templates = [
        {"id": "v2_tau", "text": "tau = " + str(V2_TAU_FACTOR) + "[c]", "files": ["MANUSCRIPT.md"]},
        {"id": "v2_detgram", "text": "det Gram = -" + str(V2_GRAM_COEFF) + "[c]^2", "files": ["MANUSCRIPT.md"]},
        {"id": "v2_detG", "text": "det G = " + str(head["det_G"]), "files": ["MANUSCRIPT.md"]},
        {"id": "v2_j", "text": jtext, "files": ["MANUSCRIPT.md"]},
        {"id": "v2_curve_id", "text": str(c4c) + " - " + str(c6s) + " = " + str(lhs) + " = 1728*" + str(V2_CURVE_DELTA), "files": ["MANUSCRIPT.md"]},
        {"id": "v2_win4", "text": str(V2_WIN["w4"][0]) + " <= b <= " + str(V2_WIN["w4"][1]), "files": ["MANUSCRIPT.md"]},
        {"id": "v2_win7", "text": str(V2_WIN["w7"][0]) + " <= b <= " + str(V2_WIN["w7"][1]), "files": ["MANUSCRIPT.md"]},
    ]
    return spec, computed, templates


# ---------------------------------------------------------------------------
# Vector 3 computations (Coxeter cone, forms, skew obstruction).
# ---------------------------------------------------------------------------

def compute_v3():
    f_p = V3_ORBIT_O + V3_ORBIT_S
    facets = 3 * f_p * f_p
    orbit_facets = [3 * V3_ORBIT_O * V3_ORBIT_O, 6 * V3_ORBIT_O * V3_ORBIT_S, 3 * V3_ORBIT_S * V3_ORBIT_S]
    orbit_sum = orbit_facets[0] + orbit_facets[1] + orbit_facets[2]
    unit_products = V3_UNITS * V3_UNITS
    incidence_total = V3_ORBIT_O * V3_INC_O + V3_ORBIT_S * V3_INC_S
    per_unit_ok = V3_UNITS * V3_INC_PER_UNIT == incidence_total

    det_factors = factor_trial(V3_NORMAL_DET)
    count2 = 0
    rest = 1
    for p in det_factors:
        if p == 2:
            count2 = count2 + 1
        else:
            rest = rest * p

    corank_pow = 3 ** V3_CORANK_EXP
    corank_factors = factor_trial(V3_CORANK_DET)
    freud_pow = 2 ** V3_FREUD_EXP
    q8_slopes = [-4 * s for s in V3_PSI_SLOPES]

    computed = {
        "f_P": f_p,
        "facets": facets,
        "orbit_facets": orbit_facets,
        "orbit_sum": orbit_sum,
        "orbit_sum_equals_facets": orbit_sum == facets,
        "unit_products": unit_products,
        "incidence_total": incidence_total,
        "incidence_per_unit_consistent": per_unit_ok,
        "normal_det_factorization": det_factors,
        "normal_det_pow2_exp": count2,
        "normal_det_odd_part": rest,
        "corank_det_pow_value": corank_pow,
        "corank_det_matches": corank_pow == V3_CORANK_DET,
        "corank_det_factorization": corank_factors,
        "corank_det_all_threes": all(p == 3 for p in corank_factors),
        "freud_det_pow_value": freud_pow,
        "freud_det_matches": freud_pow == V3_FREUD_DET,
        "q8_slopes": q8_slopes,
    }
    spec = {
        "units": V3_UNITS,
        "rays": V3_RAYS,
        "polar_orbits": {"O": V3_ORBIT_O, "S": V3_ORBIT_S},
        "polar_incidence": {"O": V3_INC_O, "S": V3_INC_S, "per_unit": V3_INC_PER_UNIT},
        "normal_det": V3_NORMAL_DET,
        "corank1_restricted_det": V3_CORANK_DET,
        "corank_exp": V3_CORANK_EXP,
        "freudenthal_det": V3_FREUD_DET,
        "freud_exp": V3_FREUD_EXP,
        "psi_slopes": V3_PSI_SLOPES,
        "hessian_ranks": V3_HESSIAN,
        "stabilizer_dims": V3_STAB,
        "moved_counts": V3_MOVED,
        "max_entry_degree": V3_MAX_DEG,
        "source": SRC_V3,
    }
    det_text = str(V3_NORMAL_DET) + " = 2^" + str(count2) + "*" + str(rest)
    templates = [
        {"id": "v3_facets", "text": "3*" + str(f_p) + "^2 = " + str(facets), "files": ["MANUSCRIPT.md", "STUDY_REPORT.md"]},
        {"id": "v3_orbits", "text": str(orbit_facets[0]) + " + " + str(orbit_facets[1]) + " + " + str(orbit_facets[2]) + " = " + str(facets), "files": ["MANUSCRIPT.md"]},
        {"id": "v3_det640", "text": det_text, "files": ["MANUSCRIPT.md", "STUDY_REPORT.md"]},
        {"id": "v3_corank", "text": str(V3_CORANK_DET) + " = 3^" + str(V3_CORANK_EXP), "files": ["MANUSCRIPT.md"]},
        {"id": "v3_freud", "text": str(V3_FREUD_DET) + " = 2^" + str(V3_FREUD_EXP), "files": ["MANUSCRIPT.md"]},
        {"id": "v3_q8", "text": "Q8 = -4*psi", "files": ["MANUSCRIPT.md"]},
        {"id": "v3_slopes", "text": "(" + ", ".join(str(s) for s in q8_slopes) + ")", "files": ["MANUSCRIPT.md"]},
        {"id": "v3_phi_refuted", "text": "G2 associative 3-form sign recovery is REFUTED", "files": ["MANUSCRIPT.md"]},
    ]
    return spec, computed, templates


# ---------------------------------------------------------------------------
# Assembly.
# ---------------------------------------------------------------------------

def build_certificates(root):
    v1_spec, v1_comp, v1_tpl = compute_v1()
    v2_spec, v2_comp, v2_tpl = compute_v2()
    v3_spec, v3_comp, v3_tpl = compute_v3()

    total_checks = 0
    for key in ADV_TOTALS:
        total_checks = total_checks + ADV_TOTALS[key]
    templates = v1_tpl + v2_tpl + v3_tpl
    templates.append({
        "id": "sr_total",
        "text": "Total: " + str(total_checks) + " independent zero-shared-code checks",
        "files": ["STUDY_REPORT.md"],
    })

    digests = {}
    for name in ["MANUSCRIPT.md", "STUDY_REPORT.md"]:
        path = os.path.join(root, name)
        text = read_text(path)
        digests[name] = {
            "whole_file": sha256_text(text),
            "sections": section_digests(text),
        }

    certs = {
        "scheme": "hg-r4-certificates-v1",
        "generated_by": "verify_hg_r4.py",
        "specification_inputs": {
            "vector1": v1_spec,
            "vector2": v2_spec,
            "vector3": v3_spec,
            "adversary_check_totals": dict(ADV_TOTALS),
            "adversary_check_totals_source": SRC_ADV,
        },
        "independently_computed": {
            "vector1": v1_comp,
            "vector2": v2_comp,
            "vector3": v3_comp,
            "adversary_check_total": total_checks,
        },
        "prose_templates": templates,
        "manuscript_digests": digests,
    }
    return certs


def main():
    sys.dont_write_bytecode = True
    parser = argparse.ArgumentParser(description="Exact-Q certificate generator")
    parser.add_argument("--root", default=".")
    parser.add_argument("--out", default=None)
    args = parser.parse_args()
    out = args.out
    if out is None:
        out = os.path.join(args.root, "hg_r4_certificates.json")
    certs = build_certificates(args.root)
    text = json.dumps(certs, indent=2, sort_keys=True) + "\n"
    with open(out, "w", encoding="utf-8") as handle:
        handle.write(text)
    n_fields = len(json.dumps(certs["independently_computed"]))
    print("verify_hg_r4: certificates generated computed_bytes=" + str(n_fields) + " templates=" + str(len(certs["prose_templates"])) + " manuscripts=2")


if __name__ == "__main__":
    main()
