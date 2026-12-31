#!/usr/bin/env python3
"""Zero-shared-code independent verifier for the Round 4 bundle.

Re-derives every derived arithmetic field of hg_r4_certificates.json from
raw definitions with algorithms deliberately different from the generator
(Bareiss fraction-free determinants instead of cofactor expansion, direct
Vieta power sums instead of Newton identities, a 6k plus-or-minus 1 factorization
wheel instead of odd trial division, regex section splitting instead of
line iteration), then checks the live-computed prose templates and the
manuscript section digests of MANUSCRIPT.md and STUDY_REPORT.md.

This file shares no code with verify_hg_r4.py: nothing is imported and no
helper is copied. Hygiene contract: pure stdlib, inexact numeric types are
never used, no self-check statements, no division operators of any kind,
no dynamic code execution, ASCII only.

Usage:
    python3 -I -B independent_checks.py [--root DIR] [--certificates PATH]
"""

import argparse
import hashlib
import json
import os
import re
import sys
from fractions import Fraction
from math import isqrt

SLASH = chr(47)

# ---------------------------------------------------------------------------
# Sealed specification constants (independent transcription of the frozen
# vector findings and adversary reports).
# ---------------------------------------------------------------------------

N75 = 75
LAM = -7
D30 = 30
LAW_MOD = 4
PASSING = [(-7, 45), (9, 9), (11, 20), (14, 1)]
REF_ROOT = -7
REF_ROOT_MULT = 45
REF_S = 21
REF_P = 109
REF_MULT = 15
MARGIN_FACTOR = 2
POW7_EXP = 5
GRAM_DEN = 7
PRIOR_DENS = [18033911, 45395707, 226978535]

TAU_FACTOR = 2
GRAM_COEFF = 4
GAUSS = [(1, 0), (2, 0), (0, 1), (1, 1), (2, 2)]
HEAD_Q = [[2, 1], [1, 2]]
HEAD_CF = [[3, 1], [1, 3]]
HEAD_PHI = [[0, 2], [2, 0]]
HEAD_QVAL = 4
HEAD_G = [[1, 2], [2, 1]]
HEAD_QG = 4
FRZ_PHI = [[0, -2], [-1, 0]]
FRZ_G = [[1, -2], [-2, 2]]
FRZ_QG = 2
FRZ_Q = [[1, -1], [-1, 2]]
FRZ_CF = [[3, 0], [0, 3]]
ADV_PHI = [[1, 2], [2, -1]]
ADV_G = [[1, -2], [-2, 3]]
ADV_QG = 5
ADV_Q = [[1, -1], [-1, 2]]
ADV_CF = [[1, 0], [0, 1]]
CURVE_DELTA = 389
CURVE_C4 = 112
CURVE_C6 = -856
R1 = {"w4_both": 70, "w4_am": 10, "w7_both": 524, "w7_am": 101}
WIN = {"w4": [10, 69], "w7": [101, 523]}
P3 = {"w4_both": 78, "w4_am": 7, "w7_both": 704, "w7_am": 84}
P3WIN = {"w4": [7, 77], "w7": [84, 703]}

UNITS = 240
RAYS = 723
ORBIT_O = 2160
ORBIT_S = 17280
INC_O = 14
INC_S = 8
INC_PER_UNIT = 702
NORMAL_DET = 640
CORANK_DET = 2541865828329
CORANK_EXP = 26
FREUD_DET = 281474976710656
FREUD_EXP = 48
PSI_SLOPES = [-1, -1, 1]
HESSIAN = [10, 18, 27]
STAB = [78, 52, 61, 52]
MOVED = [12, 3, 12]
MAX_DEG = 2
ADV_TOTALS = {"vector1": 29, "vector2": 236, "vector3": 173, "external_scrutiny": 33}

MANUSCRIPT_FILES = ["MANUSCRIPT.md", "STUDY_REPORT.md"]


# ---------------------------------------------------------------------------
# Independent algorithms.
# ---------------------------------------------------------------------------

def det_bareiss(matrix):
    """Fraction-free Bareiss elimination with exact rational pivoting."""
    n = len(matrix)
    m = [[Fraction(x) for x in row] for row in matrix]
    sign = 1
    prev = Fraction(1)
    for k in range(n - 1):
        if m[k][k] == 0:
            piv = -1
            for i in range(k + 1, n):
                if m[i][k] != 0:
                    piv = i
                    break
            if piv < 0:
                return 0
            m[k], m[piv] = m[piv], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = m[i][j] * m[k][k] - m[i][k] * m[k][j]
                m[i][j] = Fraction(num, prev)
        prev = m[k][k]
    result = sign * m[n - 1][n - 1]
    return int(result)


def factor_wheel(n):
    """Prime factors via a 6k plus-or-minus 1 wheel, ascending."""
    out = []
    m = n
    for p in (2, 3):
        while m % p == 0:
            out.append(p)
            m = divmod(m, p)[0]
    d = 5
    step = 2
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m = divmod(m, d)[0]
        d = d + step
        step = 6 - step
    if m > 1:
        out.append(m)
    return sorted(out)


def prime_wheel(n):
    if n < 2:
        return False
    return factor_wheel(n) == [n]


def mul2(a, b):
    return [
        [a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]],
        [a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]],
    ]


def tp2(a):
    return [[a[0][0], a[1][0]], [a[0][1], a[1][1]]]


def det2x2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def scal2(s, m):
    return [[s * m[0][0], s * m[0][1]], [s * m[1][0], s * m[1][1]]]


def sign_matrix(den, signs):
    """den on the diagonal, signs on the upper triangle, mirrored below."""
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


def all_signs(count):
    out = []
    for mask in range(1 << count):
        pat = []
        for b in range(count):
            if (mask >> b) & 1 == 0:
                pat.append(1)
            else:
                pat.append(-1)
        out.append(pat)
    return out


def sha_hex(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def split_sections(text):
    """Section map via regex header spans (preamble plus each ## section)."""
    heads = list(re.finditer("(?m)^## .*$", text))
    spans = []
    if heads:
        spans.append((0, heads[0].start(), "(preamble)"))
        for i in range(len(heads)):
            end = heads[i + 1].start() if i + 1 < len(heads) else len(text)
            spans.append((heads[i].start(), end, heads[i].group(0)))
    else:
        spans.append((0, len(text), "(preamble)"))
    out = {}
    for start, end, key in spans:
        out[key] = sha_hex(text[start:end])
    return out


def load_text(path):
    with open(path, "r", encoding="utf-8") as handle:
        return handle.read()


# ---------------------------------------------------------------------------
# Live recomputation of every derived field.
# ---------------------------------------------------------------------------

def recompute_v1():
    num = N75 * (N75 - 1)
    den = LAM * LAM + N75 - 1
    bound = 0
    while (bound + 1) * den <= num:
        bound = bound + 1
    remainder = num - bound * den

    cubic = N75 * (N75 - 1) * (N75 - 2)
    law_res = cubic - divmod(cubic, LAW_MOD)[0] * LAW_MOD

    tr1 = sum(m * r for r, m in PASSING)
    tr2 = sum(m * r * r for r, m in PASSING)
    tr3 = sum(m * r * r * r for r, m in PASSING)
    tr3_mod = tr3 - divmod(tr3, LAW_MOD)[0] * LAW_MOD
    tq = divmod(cubic - tr3, 12)[0]
    trem = (cubic - tr3) - tq * 12
    rem_sum = sum(m * r for r, m in PASSING if r > 0)
    margin = MARGIN_FACTOR * rem_sum

    # Refuted spectrum: linear part direct, quadratic part via Vieta.
    rtr1 = REF_ROOT_MULT * REF_ROOT + REF_MULT * REF_S
    quad_p2 = REF_S * REF_S - 2 * REF_P
    quad_p3 = REF_S * REF_S * REF_S - 3 * REF_S * REF_P
    rtr2 = REF_ROOT_MULT * REF_ROOT * REF_ROOT + REF_MULT * quad_p2
    rtr3 = REF_ROOT_MULT * REF_ROOT * REF_ROOT * REF_ROOT + REF_MULT * quad_p3
    rtr3_mod = rtr3 - divmod(rtr3, LAW_MOD)[0] * LAW_MOD

    pow7 = 7 ** POW7_EXP
    facts = [factor_wheel(x) for x in PRIOR_DENS]
    divis = [divmod(x, pow7)[1] == 0 for x in PRIOR_DENS]
    binom = divmod(74 * 73, 2)[0]

    g3 = {}
    for pat in all_signs(3):
        d = det_bareiss(sign_matrix(GRAM_DEN, pat))
        g3[d] = g3.get(d, 0) + 1
    g4 = {}
    for pat in all_signs(6):
        d = det_bareiss(sign_matrix(GRAM_DEN, pat))
        g4[d] = g4.get(d, 0) + 1
    g3v = sorted(g3)
    g4v = sorted(g4)

    return {
        "cs_numerator": num,
        "cs_denominator": den,
        "cs_bound": bound,
        "cs_remainder": remainder,
        "d_min": N75 - bound,
        "mult_forced": bound,
        "n_cubic": cubic,
        "law_modulus": LAW_MOD,
        "law_residue": law_res,
        "passing_trace": tr1,
        "passing_trace2": tr2,
        "passing_trace3": tr3,
        "passing_trace3_mod": tr3_mod,
        "passing_t_minus": tq,
        "passing_t_remainder": trem,
        "passing_remaining_sum": rem_sum,
        "margin": margin,
        "refuted_trace": rtr1,
        "refuted_trace2": rtr2,
        "refuted_trace3": rtr3,
        "refuted_trace3_mod": rtr3_mod,
        "refuted_fails_law": rtr3_mod != law_res,
        "pow7_value": pow7,
        "denominator_factorizations": facts,
        "denominators_divisible_by_pow7": divis,
        "binom_74_2": binom,
        "den2_is_pow7_times_binom": PRIOR_DENS[1] == pow7 * binom,
        "gram3_det_values": g3v,
        "gram3_det_counts": {str(k): g3[k] for k in g3v},
        "gram3_den_cubed": GRAM_DEN ** 3,
        "gram4_det_values": g4v,
        "gram4_det_counts": {str(k): g4[k] for k in g4v},
        "gram4_den_fourth": GRAM_DEN ** 4,
    }


def datum_local(phi, g, qg, qmat, cf):
    pt = tp2(phi)
    lhs_g = mul2(mul2(pt, g), phi)
    lhs_q = mul2(mul2(pt, qmat), phi)
    return {
        "det_G": det2x2(g),
        "det_Q": det2x2(qmat),
        "det_CF": det2x2(cf),
        "phiT_G_phi_equals_qG": lhs_g == scal2(qg, g),
        "phiT_Q_phi_equals_qQ": lhs_q == scal2(qg, qmat),
        "phi_CF_commutes": mul2(phi, cf) == mul2(cf, phi),
        "G_diagonal_positive": g[0][0] > 0 and g[1][1] > 0,
    }


def recompute_v2():
    grams = []
    for re_part, im_part in GAUSS:
        tau = TAU_FACTOR * re_part
        det = -GRAM_COEFF * re_part * re_part
        grams.append({
            "c": [re_part, im_part],
            "class_re": re_part,
            "tau": tau,
            "det_gram": det,
            "det_gram_mod3": det - divmod(det, 3)[0] * 3,
        })
    collision = grams[0]["det_gram_mod3"] == grams[1]["det_gram_mod3"]

    head = datum_local(HEAD_PHI, HEAD_G, HEAD_QG, HEAD_Q, HEAD_CF)
    phi2 = mul2(HEAD_PHI, HEAD_PHI)
    head["phi_squared"] = phi2
    head["phi_squared_equals_qI"] = phi2 == scal2(HEAD_QVAL, [[1, 0], [0, 1]])
    head["lambda_squared_equals_q"] = head["phi_squared_equals_qI"]
    head["G_indefinite"] = head["det_G"] < 0 and head["G_diagonal_positive"]
    head["q_value"] = HEAD_QVAL
    head["q_G_value"] = HEAD_QG

    frozen = datum_local(FRZ_PHI, FRZ_G, FRZ_QG, FRZ_Q, FRZ_CF)
    frozen["q_G_value"] = FRZ_QG

    adv = datum_local(ADV_PHI, ADV_G, ADV_QG, ADV_Q, ADV_CF)
    adv["det_phi"] = det2x2(ADV_PHI)
    adv["phi_nonscalar"] = ADV_PHI != scal2(ADV_PHI[0][0], [[1, 0], [0, 1]])
    tr_g = ADV_G[0][0] + ADV_G[1][1]
    det_g = det2x2(ADV_G)
    disc = tr_g * tr_g - 4 * det_g
    adv["G_trace"] = tr_g
    adv["G_disc"] = disc
    if disc >= 0:
        r = isqrt(disc)
        adv["G_disc_perfect_square"] = r * r == disc
    else:
        adv["G_disc_perfect_square"] = False
    adv["q_G_value"] = ADV_QG

    c4c = CURVE_C4 ** 3
    c6s = CURVE_C6 ** 2
    lhs = c4c - c6s
    rhs = 1728 * CURVE_DELTA
    jfrac = Fraction(c4c, CURVE_DELTA)
    curve = {
        "c4_cubed": c4c,
        "c6_squared": c6s,
        "c4cubed_minus_c6squared": lhs,
        "1728_times_delta": rhs,
        "invariant_identity_holds": lhs == rhs,
        "j_num": jfrac.numerator,
        "j_den": jfrac.denominator,
        "delta_prime": prime_wheel(CURVE_DELTA),
    }

    widths = {
        "w4": WIN["w4"][1] - WIN["w4"][0] + 1,
        "w7": WIN["w7"][1] - WIN["w7"][0] + 1,
    }
    p3w = {
        "w4": P3WIN["w4"][1] - P3WIN["w4"][0] + 1,
        "w7": P3WIN["w7"][1] - P3WIN["w7"][0] + 1,
    }

    return {
        "framed_grams": grams,
        "det_collision_mod3": collision,
        "headline": head,
        "frozen_minimal": frozen,
        "adversary_minimal": adv,
        "curve389": curve,
        "r1_window_widths": widths,
        "pascal3_window_widths": p3w,
    }


def recompute_v3():
    f_p = ORBIT_O + ORBIT_S
    facets = 3 * f_p * f_p
    orbits = [3 * ORBIT_O * ORBIT_O, 6 * ORBIT_O * ORBIT_S, 3 * ORBIT_S * ORBIT_S]
    total = orbits[0] + orbits[1] + orbits[2]
    products = UNITS * UNITS
    inc_total = ORBIT_O * INC_O + ORBIT_S * INC_S
    det_factors = factor_wheel(NORMAL_DET)
    twos = 0
    odd = 1
    for p in det_factors:
        if p == 2:
            twos = twos + 1
        else:
            odd = odd * p
    corank_pow = 3 ** CORANK_EXP
    corank_factors = factor_wheel(CORANK_DET)
    freud_pow = 2 ** FREUD_EXP
    q8 = [-4 * s for s in PSI_SLOPES]
    return {
        "f_P": f_p,
        "facets": facets,
        "orbit_facets": orbits,
        "orbit_sum": total,
        "orbit_sum_equals_facets": total == facets,
        "unit_products": products,
        "incidence_total": inc_total,
        "incidence_per_unit_consistent": UNITS * INC_PER_UNIT == inc_total,
        "normal_det_factorization": det_factors,
        "normal_det_pow2_exp": twos,
        "normal_det_odd_part": odd,
        "corank_det_pow_value": corank_pow,
        "corank_det_matches": corank_pow == CORANK_DET,
        "corank_det_factorization": corank_factors,
        "corank_det_all_threes": all(p == 3 for p in corank_factors),
        "freud_det_pow_value": freud_pow,
        "freud_det_matches": freud_pow == FREUD_DET,
        "q8_slopes": q8,
    }


def expected_spec():
    return {
        "vector1": {
            "n": N75,
            "lambda": LAM,
            "d": D30,
            "passing_spectrum": [[r, m] for r, m in PASSING],
            "refuted_charpoly": {
                "linear_root": REF_ROOT,
                "linear_mult": REF_ROOT_MULT,
                "quad_sum": REF_S,
                "quad_product": REF_P,
                "quad_mult": REF_MULT,
            },
            "prior_denominators": PRIOR_DENS,
            "gram_angle_den": GRAM_DEN,
        },
        "vector2": {
            "tau_factor": TAU_FACTOR,
            "gram_coeff": GRAM_COEFF,
            "gauss_samples": [[a, b] for a, b in GAUSS],
            "headline_datum": {"Q": HEAD_Q, "C_F": HEAD_CF, "phi": HEAD_PHI, "q": HEAD_QVAL, "G": HEAD_G, "q_G": HEAD_QG},
            "frozen_minimal_datum": {"phi": FRZ_PHI, "G": FRZ_G, "q_G": FRZ_QG, "Q": FRZ_Q, "C_F": FRZ_CF},
            "adversary_minimal_datum": {"phi": ADV_PHI, "G": ADV_G, "q_G": ADV_QG, "Q": ADV_Q, "C_F": ADV_CF},
            "curve389": {"Delta": CURVE_DELTA, "c4": CURVE_C4, "c6": CURVE_C6},
            "r1_thresholds": R1,
            "r1_windows": WIN,
            "pascal3_thresholds": P3,
            "pascal3_windows": P3WIN,
        },
        "vector3": {
            "units": UNITS,
            "rays": RAYS,
            "polar_orbits": {"O": ORBIT_O, "S": ORBIT_S},
            "polar_incidence": {"O": INC_O, "S": INC_S, "per_unit": INC_PER_UNIT},
            "normal_det": NORMAL_DET,
            "corank1_restricted_det": CORANK_DET,
            "corank_exp": CORANK_EXP,
            "freudenthal_det": FREUD_DET,
            "freud_exp": FREUD_EXP,
            "psi_slopes": PSI_SLOPES,
            "hessian_ranks": HESSIAN,
            "stabilizer_dims": STAB,
            "moved_counts": MOVED,
            "max_entry_degree": MAX_DEG,
        },
        "adversary_check_totals": dict(ADV_TOTALS),
    }


def expected_templates(v1, v2, v3):
    total = 0
    for key in ADV_TOTALS:
        total = total + ADV_TOTALS[key]
    head = v2["headline"]
    curve = v2["curve389"]
    grams = v2["framed_grams"]
    out = [
        ("v1_cs_bound", "mult(-7) <= " + str(v1["cs_bound"]), ["MANUSCRIPT.md"]),
        ("v1_d_min", "d >= " + str(v1["d_min"]), ["MANUSCRIPT.md"]),
        ("v1_law", "tr(S^3) = " + str(v1["law_residue"]) + " (mod " + str(v1["law_modulus"]) + ")", ["MANUSCRIPT.md"]),
        ("v1_pass_tr3", "tr(S^3) = " + str(v1["passing_trace3"]), ["MANUSCRIPT.md"]),
        ("v1_refuted_tr3", str(v1["refuted_trace3"]) + " = " + str(v1["refuted_trace3_mod"]) + " (mod " + str(v1["law_modulus"]) + ")", ["MANUSCRIPT.md"]),
        ("v1_margin", "margin " + str(v1["margin"]) + " = " + str(MARGIN_FACTOR) + "*" + str(v1["passing_remaining_sum"]), ["MANUSCRIPT.md"]),
        ("v1_pow7", "7^" + str(POW7_EXP) + " = " + str(v1["pow7_value"]), ["MANUSCRIPT.md"]),
        ("v1_gram3", "{" + ", ".join(str(x) for x in v1["gram3_det_values"]) + "}" + SLASH + str(v1["gram3_den_cubed"]), ["MANUSCRIPT.md"]),
        ("v1_gram4", "{" + ", ".join(str(x) for x in v1["gram4_det_values"]) + "}" + SLASH + str(v1["gram4_den_fourth"]), ["MANUSCRIPT.md"]),
        ("v1_n0_scope", "classified N0", ["MANUSCRIPT.md"]),
        ("v2_tau", "tau = " + str(TAU_FACTOR) + "[c]", ["MANUSCRIPT.md"]),
        ("v2_detgram", "det Gram = -" + str(GRAM_COEFF) + "[c]^2", ["MANUSCRIPT.md"]),
        ("v2_detG", "det G = " + str(head["det_G"]), ["MANUSCRIPT.md"]),
        ("v2_j", "j = " + str(curve["j_num"]) + SLASH + str(curve["j_den"]), ["MANUSCRIPT.md"]),
        ("v2_curve_id", str(curve["c4_cubed"]) + " - " + str(curve["c6_squared"]) + " = " + str(curve["c4cubed_minus_c6squared"]) + " = 1728*" + str(CURVE_DELTA), ["MANUSCRIPT.md"]),
        ("v2_win4", str(WIN["w4"][0]) + " <= b <= " + str(WIN["w4"][1]), ["MANUSCRIPT.md"]),
        ("v2_win7", str(WIN["w7"][0]) + " <= b <= " + str(WIN["w7"][1]), ["MANUSCRIPT.md"]),
        ("v3_facets", "3*" + str(v3["f_P"]) + "^2 = " + str(v3["facets"]), ["MANUSCRIPT.md", "STUDY_REPORT.md"]),
        ("v3_orbits", str(v3["orbit_facets"][0]) + " + " + str(v3["orbit_facets"][1]) + " + " + str(v3["orbit_facets"][2]) + " = " + str(v3["facets"]), ["MANUSCRIPT.md"]),
        ("v3_det640", str(NORMAL_DET) + " = 2^" + str(v3["normal_det_pow2_exp"]) + "*" + str(v3["normal_det_odd_part"]), ["MANUSCRIPT.md", "STUDY_REPORT.md"]),
        ("v3_corank", str(CORANK_DET) + " = 3^" + str(CORANK_EXP), ["MANUSCRIPT.md"]),
        ("v3_freud", str(FREUD_DET) + " = 2^" + str(FREUD_EXP), ["MANUSCRIPT.md"]),
        ("v3_q8", "Q8 = -4*psi", ["MANUSCRIPT.md"]),
        ("v3_slopes", "(" + ", ".join(str(s) for s in v3["q8_slopes"]) + ")", ["MANUSCRIPT.md"]),
        ("v3_phi_refuted", "G2 associative 3-form sign recovery is REFUTED", ["MANUSCRIPT.md"]),
        ("sr_total", "Total: " + str(total) + " independent zero-shared-code checks", ["STUDY_REPORT.md"]),
    ]
    return out


# ---------------------------------------------------------------------------
# Comparison engine.
# ---------------------------------------------------------------------------

def flatten(d, prefix=()):
    out = []
    for key in sorted(d.keys()):
        value = d[key]
        if isinstance(value, dict):
            out.extend(flatten(value, prefix + (key,)))
        else:
            out.append((prefix + (key,), value))
    return out


def navigate(obj, path):
    cur = obj
    for key in path:
        cur = cur[key]
    return cur


def main():
    sys.dont_write_bytecode = True
    parser = argparse.ArgumentParser(description="Zero-shared-code independent verifier")
    parser.add_argument("--root", default=".")
    parser.add_argument("--certificates", default=None)
    args = parser.parse_args()
    cert_path = args.certificates
    if cert_path is None:
        cert_path = os.path.join(args.root, "hg_r4_certificates.json")

    with open(cert_path, "r", encoding="utf-8") as handle:
        certs = json.load(handle)

    failures = []
    checks = 0

    def compare(label, expected, found):
        nonlocal checks
        checks = checks + 1
        if expected != found:
            failures.append("FAIL: " + label + " expected " + repr(expected) + " found " + repr(found))

    # 1. Specification inputs (provenance strings are protected by the
    # byte-identical regeneration comparison in the orchestrator, so only
    # arithmetic leaves are compared here).
    spec_expected = flatten(expected_spec())
    for path, value in spec_expected:
        label = "spec:" + ".".join(path)
        try:
            found = navigate(certs["specification_inputs"], path)
        except KeyError:
            found = "<missing>"
        compare(label, value, found)

    # 2. Independently computed fields, re-derived live.
    v1 = recompute_v1()
    v2 = recompute_v2()
    v3 = recompute_v3()
    total = 0
    for key in ADV_TOTALS:
        total = total + ADV_TOTALS[key]
    computed_expected = flatten({
        "vector1": v1,
        "vector2": v2,
        "vector3": v3,
        "adversary_check_total": total,
    })
    for path, value in computed_expected:
        label = "computed:" + ".".join(path)
        try:
            found = navigate(certs["independently_computed"], path)
        except KeyError:
            found = "<missing>"
        compare(label, value, found)

    # 3. Prose templates: regenerate live, compare to the sealed list, and
    # require presence in each listed manuscript file.
    templates_expected = expected_templates(v1, v2, v3)
    sealed_templates = {}
    for entry in certs["prose_templates"]:
        sealed_templates[entry["id"]] = (entry["text"], entry["files"])
    compare("templates:count", len(templates_expected), len(certs["prose_templates"]))
    texts = {}
    for name in MANUSCRIPT_FILES:
        texts[name] = load_text(os.path.join(args.root, name))
    for tid, text, files in templates_expected:
        if tid in sealed_templates:
            compare("template:" + tid + ":text", text, sealed_templates[tid][0])
            compare("template:" + tid + ":files", files, sealed_templates[tid][1])
        else:
            checks = checks + 1
            failures.append("FAIL: template:" + tid + " missing from certificates")
        for fname in files:
            checks = checks + 1
            if text not in texts[fname]:
                failures.append("FAIL: template:" + tid + " text absent from " + fname)

    # 4. Manuscript digests: whole file plus every section.
    for name in MANUSCRIPT_FILES:
        text = texts[name]
        sealed = certs["manuscript_digests"][name]
        compare("digest:" + name + ":whole", sha_hex(text), sealed["whole_file"])
        sections = split_sections(text)
        compare("digest:" + name + ":section_count", len(sections), len(sealed["sections"]))
        for key in sorted(sections.keys()):
            if key in sealed["sections"]:
                compare("digest:" + name + ":section:" + key, sections[key], sealed["sections"][key])
            else:
                checks = checks + 1
                failures.append("FAIL: digest:" + name + ":section:" + key + " missing from certificates")

    if failures:
        for line in failures:
            print(line)
        print("INDEPENDENT CHECKS FAILED: " + str(len(failures)) + " failures out of " + str(checks) + " checks")
        sys.exit(1)
    print("INDEPENDENT CHECKS PASSED: " + str(checks) + " checks")


if __name__ == "__main__":
    main()
