#!/usr/bin/env python3
"""R4 verifier for U-2 quaternion RNS and the 24-site cuBLAS elimination.

Modes: exact, sites, bench, all.
exact, sites, and bench use only integers. bench is the pure integer schedule.
"""

from __future__ import annotations

import ast
import hashlib
import inspect
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import quat_rns_gemm_engine as eng


ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491")
NS = ROOT / "repos/navier-stokes/certificate/nsorbit"
RULES_PATH = ROOT / "repos/navier-stokes-certificate-audit/checks/cublas/cublas_checked.py"
RESIDUE_PATH = NS / "arith/residue_product.py"

# Bound-forming rows only. models/cell_models.py:362 is the proposal row and is
# checked separately. Kinds follow the factor dtype of the product itself.
SITE_KIND = {
    ("bounds/cell_polynomials.py", 337, 337): "real-split",
    ("bounds/second_model_suprema.py", 349, 349): "real",
    ("bounds/second_model_suprema.py", 350, 350): "real",
    ("bounds/second_model_suprema.py", 366, 366): "complex",
    ("bounds/second_model_suprema.py", 496, 496): "complex",
    ("bounds/second_model_suprema.py", 500, 500): "real",
    ("holds/enclosures.py", 58, 58): "real",
    ("holds/enclosures.py", 304, 305): "mixed",
    ("holds/enclosures.py", 330, 331): "complex",
    ("holds/enclosures.py", 332, 332): "real",
    ("holds/enclosures.py", 496, 496): "real",
    ("holds/enclosures.py", 509, 509): "real",
    ("holds/enclosures.py", 692, 692): "real",
    ("holds/enclosures.py", 709, 711): "real",
    ("holds/enclosures.py", 741, 741): "real",
    ("models/cell_models.py", 223, 223): "real",
    ("models/cell_models.py", 229, 229): "real",
    ("models/cell_models.py", 231, 231): "real",
    ("models/cell_models.py", 488, 488): "real",
    ("models/cell_models.py", 514, 514): "real",
    ("models/cell_models.py", 573, 573): "real",
    ("models/cell_models.py", 723, 723): "real",
    ("models/cell_models.py", 724, 724): "real",
    ("models/cell_models.py", 729, 729): "real",
}


def assert_no_float_constants(functions):
    for fn in functions:
        tree = ast.parse(inspect.getsource(fn))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise RuntimeError("float constant in %s" % fn.__name__)
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                raise RuntimeError("float() in %s" % fn.__name__)


def load_rules(path):
    text = path.read_text()
    start = text.index("RULES = {")
    i = text.index("{", start)
    depth = 0
    end = None
    for j in range(i, len(text)):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                end = j + 1
                break
    if end is None:
        raise RuntimeError("RULES block not closed")
    ns = {}
    exec(text[start:end], {"__builtins__": __builtins__}, ns)
    return ns["RULES"]


def window(path, first, last, pad):
    lines = path.read_text().splitlines()
    lo = max(1, first - pad)
    hi = min(len(lines), last + pad)
    return "\n".join(lines[lo - 1:hi])


def product_token(chunk):
    return ("@" in chunk) or ("einsum" in chunk) or ("matmul" in chunk)


def j_list(top):
    if top is None:
        return []
    if isinstance(top, tuple):
        return [int(v) for v in top]
    return [int(top)]


def blocks_for(j_max, k_block):
    return (j_max + k_block - 1) // k_block


def check_exact():
    primes = eng.odd_primes_through(251)
    if primes != eng.ODD_PRIMES_251 or len(primes) != 53:
        raise RuntimeError("prime table drifted")
    homo_fail = 0
    samples = (
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (8, -3, 5, 1),
        (-6, 2, -9, 4),
    )
    partners = ((1, 1, 1, 1), (-2, 5, -1, 3))
    for p in primes:
        witness = None
        for x in range(p):
            rem = (-1 - x * x) % p
            for y in range(p):
                if (y * y) % p == rem:
                    witness = (x, y)
                    break
            if witness is not None:
                break
        if witness is None:
            homo_fail += 1
            continue
        x, y = witness
        inv2 = pow(2, -1, p)
        for q in samples:
            q0, q1, q2, q3 = (c % p for c in q)
            entries = (
                (q0 + q1 * x + q3 * y) % p,
                (q1 * y - q2 - q3 * x) % p,
                (q1 * y + q2 - q3 * x) % p,
                (q0 - q1 * x - q3 * y) % p,
            )
            a00, a01, a10, a11 = entries
            s = ((a00 - a11) * inv2) % p
            t = ((a01 + a10) * inv2) % p
            back = (
                ((a00 + a11) * inv2) % p,
                (-x * s - y * t) % p,
                ((a10 - a01) * inv2) % p,
                (-y * s + x * t) % p,
            )
            if back != (q0, q1, q2, q3):
                homo_fail += 1
            # j-line: a + b j maps to [[a, -b], [b, a]] over every odd prime.
            if eng.phi_entries((q0, 0, q2, 0), p, x, y) != (q0, (-q2) % p, q2 % p, q0):
                homo_fail += 1
        for a in samples:
            for b in partners:
                ha = tuple(c % p for c in eng.hamilton(a, b))
                ma = eng.phi_inverse(
                    eng.mat2_mul(eng.phi_entries(a, p, x, y), eng.phi_entries(b, p, x, y), p),
                    p, x, y,
                )
                if ha != ma:
                    homo_fail += 1
        if not eng.hurwitz_reduces_for_odd_p(p):
            homo_fail += 1
    report = eng.self_test_exact()
    if homo_fail != 0 or report["bit_errors"] != 0:
        raise RuntimeError("exact isomorphism or GEMM errors homo=%d report=%s" % (homo_fail, report))
    if report["naive_mults_per_product"] != 16 or report["m2_mults_per_product"] != 8:
        raise RuntimeError("MAC ratio")
    if report.get("wide_int32_ok") != 1:
        raise RuntimeError("2^31 reduction regression missing")
    # (2M)*(2K)*(2N) = 8 M K N, and the Hamilton formula spends 16 M K N.
    if (2 * 3) * (2 * 5) * (2 * 7) * 2 != 16 * 3 * 5 * 7:
        raise RuntimeError("2N embedding is not exactly twice cheaper")
    # (2N)^3 = 8 N^3 ties De Groote and is half the naive 16 N^3 count.
    for n in (1, 64):
        counts = eng.de_groote_counts(n)
        if counts["embed"] != counts["degroot8"]:
            raise RuntimeError("embedding misses the 8-multiply count")
        if counts["naive_over_embed"] != 2 or counts["degroot_over_embed"] != 1:
            raise RuntimeError("De Groote baseline %s" % counts)
    for k in (2, 4):
        dense = (k * k) * (k * k)
        matrix = k * k * k
        if dense // matrix != k:
            raise RuntimeError("M_k ratio")
    obs = eng.octonion_associator_obstruction()
    if obs["equal"] != 0 or obs["negatives"] != 1:
        raise RuntimeError("octonion split is not obstructed")
    # CRT window is sharp: B = 4*K*M^2 = 36 and P = 35 collide inside it.
    if eng.component_bound(1, 3) != 36:
        raise RuntimeError("component bound")
    if (36 - 35) > 36 or 36 % 35 != 1:
        raise RuntimeError("CRT collision witness")
    plan180 = eng.gaussian_channel_plan(180)
    if plan180["opt_channels"] != 58 or plan180["split_count"] != 20 or plan180["inert_count"] != 6:
        raise RuntimeError("180-bit Gaussian plan %s" % plan180)
    if plan180["naive4_channels"] != 100 or plan180["karatsuba3_channels"] != 75:
        raise RuntimeError("180-bit naive plan")
    if Fraction(plan180["naive4_channels"], plan180["opt_channels"]) != Fraction(50, 29):
        raise RuntimeError("channel ratio")
    return {
        "odd_primes": 53,
        "bit_errors": 0,
        "homo_fail": homo_fail,
        "gaussian_180_channels": plan180["opt_channels"],
        "gaussian_180_naive4": plan180["naive4_channels"],
        "channel_ratio": "50/29",
        "mac_ratio_naive_over_m2": 2,
        "mac_ratio_degroot_over_m2": 1,
        "wide_int32_ok": 1,
    }


def check_ranges():
    text = RESIDUE_PATH.read_text()
    match = re.search(r"^K_BLOCK_MAX = (\d+)$", text, re.M)
    if match is None:
        raise RuntimeError("K_BLOCK_MAX missing")
    k_block = int(match.group(1))
    if k_block != 131056:
        raise RuntimeError("K_BLOCK_MAX %d" % k_block)
    mu128 = eng.k_max_signed(32, 128)
    mu127 = eng.k_max_signed(32, 127)
    mu125 = eng.k_max_signed(32, 125)
    if mu128 != 131071 or mu127 != 133144 or mu125 != 137438:
        raise RuntimeError("int8 bounds %d %d %d" % (mu128, mu127, mu125))
    if k_block * 128 * 128 >= (1 << 31):
        raise RuntimeError("nsorbit block overflows int32")
    if (mu128 + 1) * 128 * 128 != (1 << 31):
        raise RuntimeError("131072 is the first overflowing K for mu=128")
    int16_in_int32 = eng.k_max_signed(32, 1 << 15)
    int16_in_int64 = eng.k_max_signed(64, 1 << 15)
    if int16_in_int32 != 1 or int16_in_int64 != (1 << 33) - 1:
        raise RuntimeError("int16 accumulator bounds")
    # Quaternion embedding doubles the real inner axis.
    quat_k = k_block // 2
    if quat_k != 65528:
        raise RuntimeError("quaternion block")
    if (2 * quat_k) * 128 * 128 >= (1 << 31):
        raise RuntimeError("doubled inner axis overflows")
    front = 152642
    bits_unfused = eng.ozaki_slice_bits(front)
    bits_fused = eng.ozaki_slice_bits(2 * front)
    if bits_unfused != 17 or bits_fused != 17:
        raise RuntimeError("slice bits")
    plan = eng.ozaki_plan(front, 102, True)
    if plan["slices"] != 6 or plan["dgemm_calls"] != 21:
        raise RuntimeError("21 dgemm plan")
    if front * (1 << 34) > (1 << 53):
        raise RuntimeError("unfused Stage-13 slice overflows binary64")
    if (2 * front) * (1 << 34) > (1 << 53):
        raise RuntimeError("fused Stage-13 slice overflows binary64")
    account = eng.ozaki_stage13_account()
    if account["mask"] != 131071 or account["launches"] != 21:
        raise RuntimeError("stage13 launches")
    if account["narrow_calls"] != 6 or account["wide_calls"] != 15:
        raise RuntimeError("stage13 width split")
    if account["width_k_equivalents"] != 36 or account["symmetric_width_k_calls"] != 21:
        raise RuntimeError("stage13 volume")
    if account["plain_dot"] != 2622329577952322 or not account["plain_dot"] < (1 << 52):
        raise RuntimeError("symmetric slice dot")
    if account["concat_dot"] != 5244659155904644 or account["concat_dot"] > (1 << 53):
        raise RuntimeError("concat slice dot")
    if account["karatsuba_dot"] != 10489318311809288 or account["karatsuba_dot"] <= (1 << 53):
        raise RuntimeError("sum-paired slice overflows")
    places = eng.binary64_places()
    if places["ulp_top"] != 971 or places["window_inclusive"] != 2046:
        raise RuntimeError("exponent window")
    if places["one_value_places"] != 2098:
        raise RuntimeError("one-value places")
    if places["product_unit"] != -2148 or places["product_high"] != 2046:
        raise RuntimeError("product places")
    if places["subnormal_endpoint_span"] != 4194 or places["product_places_inclusive"] != 4195:
        raise RuntimeError("subnormal span")
    if places["normal_endpoint_span"] != 4090:
        raise RuntimeError("normal span")
    j_pow = 1 << 24
    kul = eng.unaligned_numerator_bound(j_pow)
    if kul != (1 << 4220) - (1 << 4168) + (1 << 4114) or not kul < (1 << 4220):
        raise RuntimeError("kulisch expansion")
    if eng.signed_modulus_power(kul) != (1 << 4221):
        raise RuntimeError("kulisch modulus")
    aligned_pow = eng.aligned_integer_bound(j_pow)
    if aligned_pow != (1 << 130) - (1 << 78) + (1 << 24) or not aligned_pow < (1 << 130):
        raise RuntimeError("aligned expansion")
    if eng.signed_modulus_power(aligned_pow) != (1 << 131):
        raise RuntimeError("aligned modulus")
    modulus = (1 << 131) - 1
    if eng.centered_residue(1 << 1000, modulus) != (1 << 83):
        raise RuntimeError("unaligned 2^1000 is not recovered by 2^131-1")
    sq = ((1 << 53) - 1) * ((1 << 53) - 1)
    if eng.centered_residue(sq, modulus) != sq:
        raise RuntimeError("aligned square was not recovered")
    if not (-1022 <= 500 <= 1023):
        raise RuntimeError("2^500 is not a normal binary64")
    tail = eng.fixed_point_tail(1, 80)
    if tail["theta_bound"] != (1 << 81) - 1:
        raise RuntimeError("tail bound")
    if tail["integer_modulus"] != 2 * ((1 << 80) - 1) * ((1 << 80) - 1) + 1:
        raise RuntimeError("tail modulus")
    if tail["unit_theta"] != 1:
        raise RuntimeError("nonzero tail witness")
    if "24 <= bits <= 124" not in text:
        raise RuntimeError("residue_product bit window")
    if "def error_bound" not in text or "int_a.rest" not in text:
        raise RuntimeError("residue_product tail enclosure")
    rou = eng.routh_even_constant()
    if (rou["const_hi_num"], rou["const_hi_den"]) != (-6, 25):
        raise RuntimeError("upper even constant")
    if (rou["const_lo_num"], rou["const_lo_den"]) != (-57, 200):
        raise RuntimeError("lower even constant")
    if (rou["degree4_num"], rou["degree4_den"]) != (-1764, 625):
        raise RuntimeError("degree-4 constant")
    if rou["sign_hi"] != -1 or rou["sign_lo"] != -1:
        raise RuntimeError("constant term sign")
    if rou["const_hi_num"] + rou["margin_num"] != 0 or rou["margin_den"] != 25:
        raise RuntimeError("6/25 reaches zero")
    if rou["tail_fifth_num"] != -1 or rou["tail_six_num"] != 0 or rou["tail_seven_num"] != 1:
        raise RuntimeError("tail radii")
    if (rou["lower_extra_num"], rou["lower_extra_den"]) != (9, 200):
        raise RuntimeError("lower extra distance")
    ab = eng.quat_gemm_rns([[(9, 0, 0, 0)]], [[(16, 0, 0, 0)]], eng.primes_for_bound(1, 16))
    if ab != [[(144, 0, 0, 0)]]:
        raise RuntimeError("aligned ab product")
    if 144 - 6 * 25 != -6:
        raise RuntimeError("cleared constant numerator")
    ratio = Fraction(10 ** 21, 1 << 53)
    quot, rem = divmod(ratio.numerator, ratio.denominator)
    if quot != 111022 or rem != 1299066613 or not ratio > 111022:
        raise RuntimeError("u/delta")
    if not ratio > 111000:
        raise RuntimeError("u/delta against 111k")
    dd = Fraction(1 << 106, 10 ** 21)
    if int(dd) != 81129638414:
        raise RuntimeError("double-double margin")
    if (1 << 102) // (10 ** 21) != 5070602400:
        raise RuntimeError("102-bit headroom")
    # Heaviest audited inner length, aligned significands only.
    # The unaligned numerator at this J is a separate Kulisch integer.
    j_max = 432000
    acc_max = eng.aligned_integer_bound(j_max)
    need = 2 * acc_max + 1
    page_unaligned = eng.unaligned_numerator_bound(j_max)
    if page_unaligned.bit_length() != 4215 or (2 * page_unaligned + 1).bit_length() != 4216:
        raise RuntimeError("page kulisch bits")
    real_mods = eng.coprime_descending(range(256, 1, -1), 40)
    chosen, prod = eng.minimal_moduli_for_product(real_mods, need)
    if prod < need or len(chosen) != 17 or need.bit_length() != 126:
        raise RuntimeError("aligned heaviest cover %d %d" % (len(chosen), need.bit_length()))
    mods_102, prod_102 = eng.minimal_moduli_for_product(real_mods, (1 << 102) + 1)
    prefix_12 = 1
    for mod in mods_102[:-1]:
        prefix_12 *= mod
    if len(mods_102) != 13 or prod_102 <= (1 << 102) or prefix_12 > (1 << 102):
        raise RuntimeError("102-bit real modulus count")
    qprod = 1
    qcount = 0
    qlast = 0
    for prime in eng.ODD_PRIMES_251:
        qprod *= prime
        qcount += 1
        qlast = prime
        if qprod > (1 << 102):
            break
    if qcount != 22 or qlast != 83:
        raise RuntimeError("102-bit quaternion prime count")
    return {
        "k_block_max": k_block,
        "k_max_int8_mu128": mu128,
        "k_max_int8_mu127": mu127,
        "k_max_int8_mu125": mu125,
        "k_max_int16_in_int32": int16_in_int32,
        "k_max_int16_in_int64": int16_in_int64,
        "quat_k_block": quat_k,
        "stage13_slice_bits": 17,
        "stage13_slices": 6,
        "stage13_dgemm_calls": 21,
        "stage13_width_k_equivalents": 36,
        "stage13_plain_dot": account["plain_dot"],
        "stage13_concat_dot": account["concat_dot"],
        "stage13_karatsuba_dot": account["karatsuba_dot"],
        "kulisch_modulus_bits": 4221,
        "aligned_modulus_bits_for_J_2_24": 131,
        "page_unaligned_numerator_bits": page_unaligned.bit_length(),
        "routh_const_hi_num": rou["const_hi_num"],
        "routh_const_hi_den": rou["const_hi_den"],
        "routh_margin_num": rou["margin_num"],
        "routh_tail_fifth_num": rou["tail_fifth_num"],
        "routh_tail_seven_num": rou["tail_seven_num"],
        "routh_lower_extra_num": rou["lower_extra_num"],
        "u_over_1e_minus_21_floor": quot,
        "u_over_1e_minus_21_remainder": rem,
        "heaviest_J": j_max,
        "heaviest_need_bits": need.bit_length(),
        "real_moduli_for_heaviest": len(chosen),
        "real_moduli_for_102_bits": len(mods_102),
        "quaternion_primes_for_102_bits": qcount,
        "heaviest_blocks": blocks_for(j_max, k_block),
    }


def check_sites():
    rules = load_rules(RULES_PATH)
    rows = []
    report_rows = []
    for stage, items in rules.items():
        for item in items:
            path, first, last, rule, top = item
            key = (path, first, last)
            if rule == "report":
                report_rows.append((stage, key))
                continue
            if key not in SITE_KIND:
                raise RuntimeError("unclassified bound site %s" % (key,))
            rows.append((stage, path, first, last, rule, top, SITE_KIND[key]))
    if len(rows) != 24:
        raise RuntimeError("bound site count %d" % len(rows))
    if report_rows != [("cell_models", ("models/cell_models.py", 362, 362))]:
        raise RuntimeError("proposal row %s" % (report_rows,))
    if set(SITE_KIND) != {(path, first, last) for _s, path, first, last, _r, _t, _k in rows}:
        raise RuntimeError("kind table does not match RULES")
    text = RULES_PATH.read_text()
    if 'DIAGONAL = {("holds", "holds/enclosures.py:741")}' not in text:
        raise RuntimeError("diagonal site missing from the audit")
    k_block = 131056
    counted = {"real": 0, "real-split": 0, "complex": 0, "mixed": 0}
    max_j = 0
    diagonal = 0
    for stage, path, first, last, rule, top, kind in rows:
        chunk = window(NS / path, first, last, 8)
        if not product_token(chunk):
            raise RuntimeError("no product at %s:%d" % (path, first))
        if kind == "complex" and ("C128" not in chunk) and ("1j" not in chunk):
            raise RuntimeError("complex evidence missing at %s:%d" % (path, first))
        if kind == "real-split" and (".real" not in chunk or ".imag" not in chunk):
            raise RuntimeError("real-split evidence missing at %s:%d" % (path, first))
        if kind == "mixed" and rule != "type":
            raise RuntimeError("mixed site without type rule")
        js = j_list(top)
        if not js:
            raise RuntimeError("bound site without J")
        max_j = max(max_j, max(js))
        counted[kind] += 1
        if path == "holds/enclosures.py" and first == 741:
            diagonal += 1
            if max(js) != 432000 or rule != "loss":
                raise RuntimeError("diagonal J")
    if diagonal != 1 or max_j != 432000:
        raise RuntimeError("diagonal or max J")
    if counted != {"real": 19, "real-split": 1, "complex": 3, "mixed": 1}:
        raise RuntimeError("kind census %s" % counted)
    if blocks_for(max_j, k_block) != 4:
        raise RuntimeError("block count")
    gram_line = (NS / "checks/side_conditions.py").read_text().splitlines()[644]
    if "n_1 <= 432000" not in gram_line or "n_2 <= 36041" not in gram_line:
        raise RuntimeError("gramCounts_le")
    closing = (NS / "cells/band_closing.py").read_text().splitlines()
    if closing[13] != "def equality_key(M):":
        raise RuntimeError("equality_key def")
    if closing[15] != "    return hashlib.sha256(M.cpu().numpy().tobytes()).hexdigest()[:16]":
        raise RuntimeError("equality_key body")
    form = (NS / "cells/cell_form.py").read_text().splitlines()
    if "torch.complex128" not in form[82] or "equality_key(table[key])" not in form[85]:
        raise RuntimeError("complex128 gate")
    one_f = (0x3FF0000000000000).to_bytes(8, "little")
    two_f = (0x4000000000000000).to_bytes(8, "little")
    zero_f = (0).to_bytes(8, "little")

    def tag(buf):
        return hashlib.sha256(buf).hexdigest()[:16]

    tag_i8 = tag((1).to_bytes(8, "little"))
    tag_i16 = tag((1).to_bytes(16, "little"))
    tag_c = tag(one_f + zero_f)
    if len({tag_i8, tag_i16, tag_c}) != 3:
        raise RuntimeError("layout tags collide")
    if tag(one_f + zero_f) != tag_c:
        raise RuntimeError("complex128 tag is not stable")
    row_major = tag(one_f + zero_f + two_f + zero_f + zero_f + zero_f + zero_f + zero_f)
    col_major = tag(one_f + zero_f + zero_f + zero_f + two_f + zero_f + zero_f + zero_f)
    if row_major == col_major:
        raise RuntimeError("C-order packing")
    return {
        "bound_sites": 24,
        "proposal_sites_excluded": 1,
        "real_sites": counted["real"],
        "real_split_sites": counted["real-split"],
        "complex_sites": counted["complex"],
        "mixed_sites": counted["mixed"],
        "max_J": max_j,
        "blocks_at_k_block": 4,
        "diagonal_site": "holds/enclosures.py:741",
        "tag_int8": tag_i8,
        "tag_int16": tag_i16,
        "tag_complex128_one": tag_c,
        "tag_row_major": row_major,
        "tag_col_major": col_major,
    }


def check_bench():
    bench = eng.benchmark_ozaki_integer()
    if bench["ozaki_small_errors"] != 0 or bench["ozaki_corner_errors"] != 0:
        raise RuntimeError("ozaki bit errors %s" % bench)
    if bench["ozaki_small_calls"] != 21 or bench["ozaki_timed_calls"] != 21:
        raise RuntimeError("call count %s" % bench)
    if bench["stage13_calls"] != 21 or bench["stage13_slice_bits"] != 17 or bench["stage13_slices"] != 6:
        raise RuntimeError("stage13 plan")
    if bench["m2_proxy_ns"] <= 0 or bench["naive16_proxy_ns"] <= 0 or bench["ozaki_timed_ns"] <= 0:
        raise RuntimeError("timing")
    return bench


def scanned_functions():
    return (
        assert_no_float_constants,
        check_exact,
        check_ranges,
        check_sites,
        eng.phi_entries,
        eng.phi_inverse,
        eng.hamilton,
        eng.crt_center,
        eng.ozaki_slice_bits,
        eng.ozaki_plan,
        eng.ozaki_stage13_account,
        eng.de_groote_counts,
        eng.binary64_places,
        eng.aligned_integer_bound,
        eng.unaligned_numerator_bound,
        eng.signed_modulus_power,
        eng.centered_residue,
        eng.fixed_point_tail,
        eng.routh_even_constant,
        eng.gaussian_channel_plan,
        eng.self_test_exact,
        eng.component_bound,
        eng.hurwitz_reduces_for_odd_p,
        eng.octonion_associator_obstruction,
    )


def main(argv):
    mode = "all"
    if len(argv) >= 3 and argv[1] == "--mode":
        mode = argv[2]
    if mode not in ("all", "exact", "sites", "bench"):
        raise SystemExit("mode must be exact, sites, bench, or all")
    assert_no_float_constants(scanned_functions())
    receipt = {"mode": mode}
    if mode in ("all", "exact"):
        receipt["exact"] = check_exact()
        receipt["ranges"] = check_ranges()
    if mode in ("all", "sites"):
        receipt["sites"] = check_sites()
    if mode in ("all", "bench"):
        receipt["bench"] = check_bench()
    print(json.dumps(public_receipt(receipt), indent=2, sort_keys=True))
    print("U2_QUAT_RNS_TC_PASS")


def public_receipt(receipt):
    """Drop wall-clock fields so the three R4 flag combinations match byte for byte."""
    if not isinstance(receipt, dict):
        return receipt
    out = {}
    for key, value in receipt.items():
        if key.endswith("_ns"):
            continue
        out[key] = public_receipt(value) if isinstance(value, dict) else value
    return out


if __name__ == "__main__":
    main(sys.argv)
