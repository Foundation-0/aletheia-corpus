#!/usr/bin/env python3
"""Stage-13 bottleneck: exact aligned residue elimination vs binary64 inertia.

The Julia repository at 54765839 has no verifier source. This script reads
only its status table, then checks the elimination arithmetic the certificate
already specifies in nsorbit/arith/residue_product.py and
nsorbit/elimination/factor.py.

Integer reconstruction uses Python ints. Binary64 uses Python floats, which
are IEEE-754 binary64. No third-party repository is modified.

Run: python3 prototype/stage13_aligned_rns.py
"""

from __future__ import annotations

import json
import math
import platform
import subprocess
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
JULIA = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
    "buckmaster_thread_lpi491/repos/navier-stokes-certificate-julia"
)
TOML = JULIA / "status" / "stages.toml"
OUT = Path(__file__).resolve().parent / "stage13_results.json"
C_SRC = Path(__file__).resolve().parent / "panel_throughput.c"
C_BIN = Path("/tmp/panel_throughput")

# residue_product.py
DIGIT_BITS = 38
REDUNDANT_BITS = 9
K_BLOCK_MAX = 131056
TILE_K = 128
MAX_MODULI = 48

# elimination/numeric.py, factor.py, front.py
BITS_PANEL_ARG = 90
BITS_INVERSE = 110
DELTA = 10 ** -21
DELTA_MAX = 10 ** -9
SUM_FACTOR_NUM = (1 << 30) + 1  # 1 + 2^{-30}, compared as a rational later
JOIN_ORDER_MAX = 152642  # checks/clauses.py joinOrder_le
TREE_ORDER_MAX = 70568  # checks/clauses.py treeOrder_le
DENSE_K_MAX = 65536  # eliminate_front_dense refuses a larger pivot count

# Carried from STATUS.md prose, not from the toml. Checked, not assumed, below.
PROSE_STAGE_6_CARRY = 38


def coprime_descending(candidates, count, avoid=()):
    kept = []
    for n in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(n, q) == 1 for q in avoid) and all(math.gcd(n, q) == 1 for q in kept):
            kept.append(n)
    return kept


def has_root_of_minus_one(n):
    return any((x * x + 1) % n == 0 for x in range(n))


REAL_MODULI = coprime_descending(range(256, 1, -1), 40)
SPLIT_MODULI = coprime_descending(
    [n for n in range(255, 2, -2) if has_root_of_minus_one(n)], 22
)
INERT_MODULI = coprime_descending(range(256, 1, -1), 18, avoid=SPLIT_MODULI)


def prefix_product(moduli, count):
    product = 1
    for modulus in moduli[:count]:
        product *= modulus
    return product


def choose_moduli(bits, complex_):
    """Same selection rule as residue_product.choose_moduli."""
    need = 2 ** (bits + REDUNDANT_BITS) + 2 ** (bits + REDUNDANT_BITS - 20)
    if not complex_:
        for count in range(len(REAL_MODULI) + 1):
            if prefix_product(REAL_MODULI, count) >= need:
                return [(p, 0) for p in REAL_MODULI[:count]]
        raise ValueError("not enough real moduli")
    admissible = []
    for a in range(len(SPLIT_MODULI) + 1):
        for b in range(len(INERT_MODULI) + 1):
            if prefix_product(SPLIT_MODULI, a) * prefix_product(INERT_MODULI, b) >= need:
                admissible.append((2 * a + 3 * b, a, b))
    if not admissible:
        raise ValueError("not enough complex moduli")
    _, a, b = min(admissible)
    return [(p, 1) for p in SPLIT_MODULI[:a]] + [(p, 2) for p in INERT_MODULI[:b]]


def plan(bits, complex_):
    moduli = choose_moduli(bits, complex_)
    product = 1
    for modulus, _kind in moduli:
        product *= modulus
    channels = sum(kind + 1 for _modulus, kind in moduli)
    need = 2 ** (bits + REDUNDANT_BITS) + 2 ** (bits - 11)
    return {
        "bits": bits,
        "complex": complex_,
        "n_mod": len(moduli),
        "n_chan": channels,
        "product": product,
        "product_bits": product.bit_length() - 1,
        "need_bits": need.bit_length() - 1,
        "covers_signed_cauchy": product >= 2 ** (bits + 1),
        "meets_source_need": product >= need,
        "moduli_head": [modulus for modulus, _kind in moduli[:4]],
    }


def crt_signed(residues, moduli):
    modulus = 1
    for p in moduli:
        modulus *= p
    total = 0
    for residue, p in zip(residues, moduli):
        cofactor = modulus // p
        total += int(residue) * cofactor * pow(int(cofactor % p), -1, p)
    value = total % modulus
    if value > modulus // 2:
        value -= modulus
    return value, modulus


def crt_dot(xs, ys, moduli):
    """Balanced CRT of the dot. Wraps when the integer lies outside (-P/2, P/2]."""
    residues = []
    for p in moduli:
        acc = 0
        for a, b in zip(xs, ys):
            acc = (acc + (a % p) * (b % p)) % p
        residues.append(acc)
    return crt_signed(residues, moduli)


def cauchy_inside(xs, ys, modulus):
    """True when ||x||_2 ||y||_2 < P/2, so the balanced representative is the dot."""
    half = modulus // 2
    return euclidean_norm_sq(xs) * euclidean_norm_sq(ys) < half * half


def rns_dot(xs, ys, moduli):
    value, modulus = crt_dot(xs, ys, moduli)
    if not cauchy_inside(xs, ys, modulus):
        raise ValueError("Cauchy bound is outside (-P/2, P/2)")
    return value, modulus


def euclidean_norm_sq(xs):
    return sum(int(a) * int(a) for a in xs)


def parse_toml(text):
    """Small TOML subset: assignments, [[tables]], and one level of nesting."""
    root = {}
    stack = [root]
    current_key = None
    for raw in text.splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        if line.startswith("[[") and line.endswith("]]"):
            path = line[2:-2].split(".")
            node = root
            for part in path[:-1]:
                node = node[part][-1]
            node.setdefault(path[-1], []).append({})
            stack[:] = [node[path[-1]][-1]]
            continue
        if "=" not in line:
            raise ValueError("unparsed toml line: %s" % raw)
        key, value = [part.strip() for part in line.split("=", 1)]
        if value.startswith('"') and value.endswith('"'):
            parsed = value[1:-1]
        else:
            parsed = int(value)
        stack[-1][key] = parsed
    return root


def recount_stages():
    data = parse_toml(TOML.read_text(encoding="utf-8"))
    rows = []
    proved = pending = conditions = 0
    for stage in data["stage"]:
        part_rows = []
        stage_n = stage_p = stage_trial = 0
        for part in stage["part"]:
            n = part["conditions"]
            got = part["proved"]
            trial = part.get("trial", 0)
            if got > n or trial > n:
                raise SystemExit("part count out of range")
            part_rows.append(
                {
                    "name": part["name"],
                    "conditions": n,
                    "proved": got,
                    "pending": n - got,
                    "trial": trial,
                }
            )
            stage_n += n
            stage_p += got
            stage_trial += trial
        state = stage["state"]
        if state == "complete":
            fits = stage_p == stage_n
        elif state == "partly complete":
            fits = 0 < stage_p < stage_n
        else:
            fits = stage_p == 0
        if not fits:
            raise SystemExit("state does not fit counts: %s" % stage["id"])
        rows.append(
            {
                "id": stage["id"],
                "name": stage["name"],
                "state": state,
                "conditions": stage_n,
                "proved": stage_p,
                "pending": stage_n - stage_p,
                "trial": stage_trial,
                "parts": part_rows,
            }
        )
        conditions += stage_n
        proved += stage_p
        pending += stage_n - stage_p
    if conditions != data["conditions"] or proved != data["proved"]:
        raise SystemExit("head totals disagree with the stage sum")
    if proved + pending != conditions:
        raise SystemExit("pending arithmetic failed")
    early = sum(row["proved"] for row in rows if row["id"] in {"1 to 3", "4", "5"})
    stage6 = next(row["proved"] for row in rows if row["id"] == "6")
    carry = early + PROSE_STAGE_6_CARRY
    by_id = {row["id"]: row for row in rows}
    pending_7_13 = sum(by_id[str(n)]["pending"] for n in range(7, 14))
    pending_7_14 = pending_7_13 + by_id["14"]["pending"]
    return {
        "date": data["date"],
        "conditions": conditions,
        "proved": proved,
        "pending": pending,
        "stages_1_to_5_proved": early,
        "stage_6_proved": stage6,
        "prose_carryover": carry,
        "prose_dec31": proved - carry,
        "pending_stages_7_to_13": pending_7_13,
        "pending_stage_14": by_id["14"]["pending"],
        "pending_stages_7_to_14": pending_7_14,
        "rows": rows,
    }


def two_sum(a, b):
    s = a + b
    bb = s - a
    err = (a - (s - bb)) + (b - bb)
    return s, err


def split_word(a):
    factor = float((1 << 27) + 1)
    c = factor * a
    hi = c - (c - a)
    return hi, a - hi


def two_prod(a, b):
    product = a * b
    ahi, alo = split_word(a)
    bhi, blo = split_word(b)
    err = ((ahi * bhi - product) + ahi * blo + alo * bhi) + alo * blo
    return product, err


def dd_dot(xs, ys):
    hi = 0.0
    lo = 0.0
    for a, b in zip(xs, ys):
        ph, pl = two_prod(a, b)
        sh, sl = two_sum(hi, ph)
        lo = (sl + lo) + pl
        hi, lo = two_sum(sh, lo)
    return hi, lo


def fp64_dot(xs, ys):
    acc = 0.0
    for a, b in zip(xs, ys):
        acc = acc + a * b
    return acc


def inertia_witness():
    """Two one-pivot Schur entries. Both inputs are exact binary64 integers.

    Dangerous case, eight products:
    2^54, 2^54, -1, -1, -1, -2^54, -2^54, +1.
    At 2^55 the unit in the last place below the power of two is 4, so each
    -1 is lost. After the large terms cancel, binary64 returns +1 and the
    exact sum is -2. A negative pivot is counted as positive: the negative-
    direction count is short by one. That is a false pass of a coercive count.

    The six-product case 2^54+2^54+3-2^54-2^54-1 is the other way: exact +2,
    binary64 -1. The count gains a spurious negative direction and rejects a
    direction that is positive. Double-double and the residue dot return the
    exact integer in both cases.
    """
    large = float(2**27)
    xs = [large, large, 1.0, 1.0, 1.0, large, large, 1.0]
    ys = [large, large, -1.0, -1.0, -1.0, -large, -large, 1.0]
    exact = sum(int(a) * int(b) for a, b in zip(xs, ys))
    fp = fp64_dot(xs, ys)
    hi, lo = dd_dot(xs, ys)
    moduli = [p for p, _kind in choose_moduli(64, False)]
    recovered, modulus = rns_dot([int(a) for a in xs], [int(b) for b in ys], moduli)
    other_x = [large, large, 1.0, large, large, 1.0]
    other_y = [large, large, 3.0, -large, -large, -1.0]
    other_exact = sum(int(a) * int(b) for a, b in zip(other_x, other_y))
    other_fp = fp64_dot(other_x, other_y)
    other_hi, other_lo = dd_dot(other_x, other_y)
    other_rns, _other_mod = rns_dot(
        [int(a) for a in other_x], [int(b) for b in other_y], moduli
    )
    return {
        "dangerous": {
            "exact": exact,
            "fp64": fp,
            "dd": hi + lo,
            "dd_parts": [hi, lo],
            "rns": recovered,
            "rns_modulus_bits": modulus.bit_length() - 1,
            "exact_negative": exact < 0,
            "fp64_positive": fp > 0,
            "dd_exact": hi + lo == exact,
            "rns_exact": recovered == exact,
            "missed_negative_pivot": exact < 0 < fp,
        },
        "false_rejection": {
            "exact": other_exact,
            "fp64": other_fp,
            "dd": other_hi + other_lo,
            "rns": other_rns,
            "dd_exact": other_hi + other_lo == other_exact,
            "rns_exact": other_rns == other_exact,
            "spurious_negative_pivot": other_fp < 0 < other_exact,
        },
    }


def norm_gate():
    """Cauchy gate from row_rests: int_norm <= 2^bits, else fault 4.

    |dot| <= ||x||_2 ||y||_2. A plan of width bits_x+bits_z with the source's
    +9 redundant bits then holds that dot. A saturated unaligned product does
    not, and a row that fails the gate must not be reduced modulo P.
    """
    bits_x = bits_y = 16
    accepted_x = [100, 80, 40, 20]
    accepted_y = [90, 70, 30, 10]
    cap = 1 << bits_x
    if euclidean_norm_sq(accepted_x) > cap * cap or euclidean_norm_sq(accepted_y) > cap * cap:
        raise SystemExit("accepted witness violates the gate")
    exact = sum(a * b for a, b in zip(accepted_x, accepted_y))
    moduli = [p for p, _kind in choose_moduli(bits_x + bits_y, False)]
    recovered, modulus = rns_dot(accepted_x, accepted_y, moduli)
    # Parallel saturated integers of Euclidean norm exactly 2^bits: one entry.
    edge_x = [1 << bits_x]
    edge_y = [-(1 << bits_y)]
    edge_exact = edge_x[0] * edge_y[0]
    edge, _edge_mod = rns_dot(edge_x, edge_y, moduli)
    # Ignore the gate: 2^16 full-scale entries. Their dot is 2^(bits+16),
    # past a 32-bit plan whose product is only about 47 bits.
    bad_len = 1 << 16
    bad = [1 << bits_x] * bad_len
    bad_exact = bad_len * ((1 << bits_x) ** 2)
    bad_recovered, _bad_mod = crt_dot(bad, bad, moduli)
    # Unaligned binary64 product, no common scale. 2^800 + 1 needs 801 bits.
    huge = [1 << 400, 1]
    huge_exact = (1 << 800) + 1
    narrow = [p for p, _kind in choose_moduli(131 - REDUNDANT_BITS, False)]
    huge_narrow, narrow_mod = crt_dot(huge, huge, narrow)
    # Exponent span +500 to -1000, shifted onto the integers, is 2^1500 (1501 bits).
    span = [1 << 1500]
    span_crt, _span_mod = crt_dot(span, [1], narrow)
    return {
        "accepted_match": recovered == exact,
        "accepted_exact": exact,
        "cauchy_edge_match": edge == edge_exact,
        "cauchy_edge": edge_exact,
        "gate_would_reject_saturated_row": euclidean_norm_sq(bad) > cap * cap,
        "saturated_dot_exceeds_plan": bad_exact >= modulus,
        "saturated_crt_differs": bad_recovered != bad_exact,
        "saturated_rns_refuses": not _rns_accepts(bad, bad, moduli),
        "unaligned_exact_bits": huge_exact.bit_length(),
        "narrow_plan_bits": narrow_mod.bit_length() - 1,
        "unaligned_crt_differs": huge_narrow != huge_exact,
        "unaligned_rns_refuses": not _rns_accepts(huge, huge, narrow),
        "span_1500_bits": (1 << 1500).bit_length(),
        "span_crt_differs": span_crt != (1 << 1500),
        "span_rns_refuses": not _rns_accepts(span, [1], narrow),
        "plan_bits_32": modulus.bit_length() - 1,
    }


def _rns_accepts(xs, ys, moduli):
    try:
        rns_dot(xs, ys, moduli)
    except ValueError:
        return False
    return True


def ozaki_concat_dot(xs, ys, bits, count):
    """General product by diagonal slice gemms plus concat of the cross pairs.

    concat(L_i, L_j) @ concat(R_j, R_i) = L_i R_j + L_j R_i, scaled by 2^{bits(i+j)}.
    """
    def digits(value):
        sign = -1 if value < 0 else 1
        mag = abs(value)
        return [sign * ((mag >> (i * bits)) & ((1 << bits) - 1)) for i in range(count)]

    left = [digits(x) for x in xs]
    right = [digits(y) for y in ys]
    acc = 0
    calls = 0
    inner_units = 0
    length = len(xs)
    for i in range(count):
        acc += sum(left[t][i] * right[t][i] for t in range(length)) << (bits * (i + i))
        calls += 1
        inner_units += length
        for j in range(i + 1, count):
            cross = 0
            for t in range(length):
                cross += left[t][i] * right[t][j] + left[t][j] * right[t][i]
            acc += cross << (bits * (i + j))
            calls += 1
            inner_units += 2 * length
    return acc, calls, inner_units


def ozaki_reconcile():
    """Two CPU schedules. Square width-K counts stay 36 and 49.

    Concat-fusion is the second schedule: 21 launches at 102 bits and 28 at
    106 bits. Each cross launch has inner length 2n, and the shifted slices
    accumulate outside binary64. Sum-first pairing is the overflow. This
    checker does not call quat_gemm_rns.
    """
    n = JOIN_ORDER_MAX
    beta = 17
    slices = 6
    slices_106 = 7
    mask = (1 << beta) - 1
    one_slice = n * mask * mask
    concat_bound = 2 * one_slice
    sum_pair = n * ((1 << (beta + 1)) - 2) ** 2
    limit = (1 << 53) - 1
    two_53 = 1 << 53
    launches = slices * (slices + 1) // 2
    launches_106 = slices_106 * (slices_106 + 1) // 2
    width_k_equivalent = slices + 2 * (launches - slices)
    width_k_106 = slices_106 + 2 * (launches_106 - slices_106)
    log2_2n = math.ceil(math.log2(2 * n))
    beta_at_2n = (53 - log2_2n) // 2
    ratio_g = math.gcd(concat_bound, two_53)
    xs = [1000, -300, 50, -7, 19]
    ys = [-80, 400, -2, 19, 6]
    exact = sum(a * b for a, b in zip(xs, ys))
    got, calls, units = ozaki_concat_dot(xs, ys, 4, 3)
    signed_left = -3 + 5 * (1 << 17)
    signed_right = 7 - (1 << 17)
    signed_exact = signed_left * signed_right
    signed_got, signed_calls, _ = ozaki_concat_dot(
        [signed_left], [signed_right], beta, 2
    )
    grain, grain_rem = divmod(1 << 80, 10**21)
    return {
        "one_slice": one_slice,
        "concat_bound": concat_bound,
        "concat_fits_binary64": concat_bound <= limit,
        "concat_under_2_53": concat_bound < two_53,
        "concat_slack": two_53 - concat_bound,
        "concat_ratio_num": concat_bound // ratio_g,
        "concat_ratio_den": two_53 // ratio_g,
        "concat_over_2_53": concat_bound / two_53,
        "sum_pair": sum_pair,
        "sum_pair_minus_2_53": sum_pair - two_53,
        "sum_pair_fits_binary64": sum_pair <= limit,
        "beta_at_2n": beta_at_2n,
        "log2_2n": log2_2n,
        "diagonals_102": slices,
        "crosses_102": launches - slices,
        "launches": launches,
        "launches_106": launches_106,
        "square_102": slices * slices,
        "square_106": slices_106 * slices_106,
        "width_k_equivalent": width_k_equivalent,
        "width_k_106": width_k_106,
        "symmetric_width_k_launches": launches,
        "toy_exact": exact,
        "toy_got": got,
        "toy_calls": calls,
        "toy_match": got == exact,
        "toy_inner_units": units,
        "signed_product": signed_exact,
        "signed_got": signed_got,
        "signed_calls": signed_calls,
        "signed_match": signed_got == signed_exact,
        "grain_80_per_1e_21": grain,
        "grain_80_remainder": grain_rem,
        "port_ratio_36_over_7": 1728 * 7 == 336 * 36,
    }


def ozaki_schedule(n):
    log2n = math.ceil(math.log2(n))
    beta = (53 - log2n) // 2
    one_slice = n * ((1 << beta) - 1) ** 2
    paired_term = ((1 << (beta + 1)) - 2) ** 2
    paired = n * paired_term
    limit = (1 << 53) - 1
    slices_102 = math.ceil(102 / beta)
    slices_106 = math.ceil(106 / beta)
    beta16 = 16
    slices_102_at_16 = math.ceil(102 / beta16)
    return {
        "n": n,
        "ceil_log2_n": log2n,
        "beta": beta,
        "one_slice_max": one_slice,
        "one_slice_bits": one_slice.bit_length(),
        "one_slice_fits_binary64": one_slice <= limit,
        "paired_max": paired,
        "paired_bits": paired.bit_length(),
        "paired_overflow": paired - limit,
        "paired_fits_binary64": paired <= limit,
        "largest_n_paired_slices_fit": limit // paired_term,
        "dgemms_102_square": slices_102 ** 2,
        "dgemms_106_square": slices_106 ** 2,
        "dgemms_102_paired_triangle": slices_102 * (slices_102 + 1) // 2,
        "beta16_slices_for_102": slices_102_at_16,
        "beta16_paired_dgemms": slices_102_at_16 * (slices_102_at_16 + 1) // 2,
        "beta16_pair_fits": n * ((1 << 17) - 2) ** 2 <= limit,
    }


def int32_tile_guard():
    signed_max = (1 << 31) - 1
    factor = 128 * 128
    step = (K_BLOCK_MAX // TILE_K) * TILE_K
    rows = []
    for length in (step, K_BLOCK_MAX, (1 << 17) - 1, 1 << 17):
        product = length * factor
        rows.append(
            {
                "inner": length,
                "product": product,
                "fits_int32": product <= signed_max,
                "slack": signed_max - product,
            }
        )
    return {"step": step, "tile_k": TILE_K, "rows": rows}


def below_delta(rounds, n, cx, unit_bits):
    """True when rounds * 10 * (cx+1) * n * 2^{-unit_bits} * (1+2^{-30}) < 1e-21.

    This is the a priori term in factor.conclude with the observed residual
    set to 0. The pair path uses unit_bits=104. Binary64 uses 53.
    """
    left = rounds * 10 * (cx + 1) * n * ((1 << 30) + 1) * (10**21)
    right = 1 << (unit_bits + 30)
    return left < right


def surplus_budget():
    rows = []
    cases = (
        ("join bound, 1 round, real", JOIN_ORDER_MAX, 1, 0),
        ("join bound, 2548 forms, real", JOIN_ORDER_MAX, 2548, 0),
        ("join bound, 13287 rounds, real", JOIN_ORDER_MAX, 13287, 0),
        ("join bound, 13288 rounds, real", JOIN_ORDER_MAX, 13288, 0),
        ("join bound, 2548 forms, complex", JOIN_ORDER_MAX, 2548, 1),
        ("tree bound, 2548 forms, real", TREE_ORDER_MAX, 2548, 0),
        ("dense pivot cap, 4 rounds, real", DENSE_K_MAX, 4, 0),
    )
    for name, n, rounds, cx in cases:
        rows.append(
            {
                "name": name,
                "n": n,
                "rounds": rounds,
                "complex": cx,
                "pair_below_1e_21": below_delta(rounds, n, cx, 104),
                "fp64_below_1e_21": below_delta(rounds, n, cx, 53),
            }
        )
    n = JOIN_ORDER_MAX
    lo, hi = 1, 10**7
    while lo < hi:
        mid = (lo + hi) // 2
        if below_delta(mid, n, 0, 104):
            lo = mid + 1
        else:
            hi = mid
    if not below_delta(lo - 1, n, 0, 104) or below_delta(lo, n, 0, 104):
        raise SystemExit("pair-budget threshold is not a crossing")
    if below_delta(1, n, 0, 53):
        raise SystemExit("binary64 budget should already miss 1e-21 at one round")
    return {"rows": rows, "first_failing_rounds_at_join_real": lo}


def storage_envelope():
    def triangle(n):
        return n * (n + 1) // 2

    def square(n):
        return n * n

    rows = []
    for name, n in (("joinOrder_le", JOIN_ORDER_MAX), ("treeOrder_le", TREE_ORDER_MAX)):
        rows.append(
            {
                "name": name,
                "n": n,
                "triangle_entries": triangle(n),
                "square_entries": square(n),
                "triangle_dd_real_bytes": triangle(n) * 16,
                "square_dd_real_bytes": square(n) * 16,
                "square_dd_complex_bytes": square(n) * 32,
            }
        )
    return rows


def quantization_radius(bits, magnitude):
    """One reconstruction at the certificate's 2^{-105} high-word term.

    error_matrix adds |out| * 2^{-105} for a real entry, then multiplies by
    (1 + 2^{-48}). This is the radius after an exact integer product, not a
    model of the dropped rest.
    """
    radius = magnitude * (2 ** -105) * (1 + 2 ** -48)
    return {
        "bits_context": bits,
        "magnitude": magnitude,
        "radius": radius,
        "below_1e_21": radius < DELTA,
        "below_1e_9": radius < DELTA_MAX,
    }


def cpu_flags():
    text = Path("/proc/cpuinfo").read_text(encoding="utf-8", errors="replace")
    line = next(row for row in text.splitlines() if row.startswith("flags"))
    flags = set(line.split(":", 1)[1].split())
    model = next(row for row in text.splitlines() if row.startswith("model name"))
    wanted = ("avx2", "avx512f", "avx512bw", "avx512vnni", "amx_int8", "amx_tile")
    return {
        "model": model.split(":", 1)[1].strip(),
        "present": {name: name in flags for name in wanted},
    }


def compile_and_time(channels):
    """Same blocked kernel for binary64 and for int8->int32. Ratio, not peak."""
    source = r"""
#define _POSIX_C_SOURCE 199309L
#include <stdint.h>
#include <stdio.h>
#include <time.h>
enum { M = 192, N = 192, K = 512, REPS = 5 };
static double wall(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}
static double fp64(const double *a, const double *b, double *c) {
    double t0 = wall();
    for (int rep = 0; rep < REPS; rep++) {
        for (int i = 0; i < M; i++) {
            for (int j = 0; j < N; j++) {
                double acc = 0.0;
                for (int k = 0; k < K; k++)
                    acc += a[(i * K) + k] * b[(k * N) + j];
                c[(i * N) + j] = acc;
            }
        }
    }
    return (wall() - t0) / REPS;
}
static double i8(const int8_t *a, const int8_t *b, int32_t *c) {
    double t0 = wall();
    for (int rep = 0; rep < REPS; rep++) {
        for (int i = 0; i < M; i++) {
            for (int j = 0; j < N; j++) {
                int32_t acc = 0;
                for (int k = 0; k < K; k++)
                    acc += (int32_t)a[(i * K) + k] * (int32_t)b[(k * N) + j];
                c[(i * N) + j] = acc;
            }
        }
    }
    return (wall() - t0) / REPS;
}
int main(void) {
    static double a[M * K], b[K * N], c[M * N];
    static int8_t ia[M * K], ib[K * N];
    static int32_t ic[M * N];
    for (int i = 0; i < M * K; i++) {
        a[i] = (i % 7) - 3;
        ia[i] = (int8_t)((i % 17) - 8);
    }
    for (int i = 0; i < K * N; i++) {
        b[i] = (i % 5) - 2;
        ib[i] = (int8_t)((i % 13) - 6);
    }
    double tf = fp64(a, b, c);
    double ti = i8(ia, ib, ic);
    long checksum = (long)c[0] + (long)c[M * N - 1] + ic[0] + ic[M * N - 1];
    printf("{\"m\":%d,\"n\":%d,\"k\":%d,\"reps\":%d,\"fp64_s\":%.9f,\"int8_s\":%.9f,\"checksum\":%ld}\n",
           M, N, K, REPS, tf, ti, checksum);
    return checksum == 0 ? 1 : 0;
}
"""
    C_SRC.write_text(source)
    build = subprocess.run(
        ["gcc", "-O3", "-march=native", "-std=c11", str(C_SRC), "-o", str(C_BIN)],
        capture_output=True,
        text=True,
        check=False,
    )
    if build.returncode != 0:
        return {"compiled": False, "stderr": build.stderr[-400:]}
    run = subprocess.run([str(C_BIN)], capture_output=True, text=True, check=False)
    if run.returncode != 0:
        return {"compiled": True, "ran": False, "stderr": run.stderr[-400:], "stdout": run.stdout[-400:]}
    measured = json.loads(run.stdout.strip().splitlines()[-1])
    measured["compiled"] = True
    measured["ran"] = True
    measured["channels_180_real"] = channels
    measured["int8_over_fp64"] = measured["int8_s"] / measured["fp64_s"]
    measured["rns180_over_one_fp64"] = channels * measured["int8_s"] / measured["fp64_s"]
    measured["rns180_over_three_fp64"] = channels * measured["int8_s"] / (3 * measured["fp64_s"])
    measured["note"] = (
        "Same triple loop, one core. Int8 is the residue width. "
        "This is a ratio on this CPU, not a BLAS peak and not a GPU tile."
    )
    return measured


def main():
    if len(REAL_MODULI) != 40 or len(SPLIT_MODULI) != 22 or len(INERT_MODULI) != 18:
        raise SystemExit("moduli pool lengths drifted from residue_product.py")
    stages = recount_stages()
    if stages["proved"] != 513 or stages["pending"] != 353:
        raise SystemExit("expected 513 proved and 353 pending")
    if stages["prose_carryover"] != 328 or stages["prose_dec31"] != 185:
        raise SystemExit("carryover arithmetic does not match STATUS.md")
    if stages["pending_stages_7_to_14"] != 353 or stages["pending_stages_7_to_13"] != 320:
        raise SystemExit("stage 7-14 split failed")
    witness = inertia_witness()
    dangerous = witness["dangerous"]
    if not (
        dangerous["exact"] == -2
        and dangerous["fp64"] == 1.0
        and dangerous["dd_exact"]
        and dangerous["rns_exact"]
        and dangerous["missed_negative_pivot"]
        and witness["false_rejection"]["spurious_negative_pivot"]
        and witness["false_rejection"]["dd_exact"]
        and witness["false_rejection"]["rns_exact"]
    ):
        raise SystemExit("inertia witness failed: %s" % witness)
    gate = norm_gate()
    if not (
        gate["accepted_match"]
        and gate["cauchy_edge_match"]
        and gate["gate_would_reject_saturated_row"]
        and gate["saturated_dot_exceeds_plan"]
        and gate["saturated_crt_differs"]
        and gate["saturated_rns_refuses"]
        and gate["unaligned_crt_differs"]
        and gate["unaligned_rns_refuses"]
        and gate["span_1500_bits"] == 1501
        and gate["span_crt_differs"]
        and gate["span_rns_refuses"]
    ):
        raise SystemExit("norm gate failed: %s" % gate)
    plans = []
    for bits, complex_ in (
        (90, False),
        (94, False),
        (110, False),
        (180, False),
        (180, True),
        (188, False),
        (204, False),
        (204, True),
        (220, False),
    ):
        plans.append(plan(bits, complex_))
    for item in plans:
        if not item["meets_source_need"] or not item["covers_signed_cauchy"]:
            raise SystemExit("plan does not cover the Cauchy range: %s" % item["bits"])
    ozaki = {
        "join": ozaki_schedule(JOIN_ORDER_MAX),
        "tree": ozaki_schedule(TREE_ORDER_MAX),
        "dense_k": ozaki_schedule(DENSE_K_MAX),
    }
    if not ozaki["join"]["one_slice_fits_binary64"] or ozaki["join"]["paired_fits_binary64"]:
        raise SystemExit("Ozaki join schedule did not match the overflow claim")
    recon = ozaki_reconcile()
    if not (
        recon["concat_fits_binary64"]
        and recon["concat_under_2_53"]
        and recon["concat_slack"] == 3762540098836348
        and recon["concat_ratio_num"] == 1311164788976161
        and recon["concat_ratio_den"] == 2251799813685248
        and recon["beta_at_2n"] == 17
        and not recon["sum_pair_fits_binary64"]
        and recon["sum_pair_minus_2_53"] == 1482119057068296
        and recon["diagonals_102"] == 6
        and recon["crosses_102"] == 15
        and recon["launches"] == 21
        and recon["launches_106"] == 28
        and recon["square_102"] == 36
        and recon["square_106"] == 49
        and recon["width_k_equivalent"] == 36
        and recon["width_k_106"] == 49
        and recon["signed_product"] == -85894365205
        and recon["signed_match"]
        and recon["signed_calls"] == 3
        and recon["toy_match"]
        and recon["grain_80_per_1e_21"] == 1208
        and recon["grain_80_remainder"] == 925819614629174706176
        and recon["port_ratio_36_over_7"]
    ):
        raise SystemExit("Ozaki reconciliation failed: %s" % recon)
    tiles = int32_tile_guard()
    if not tiles["rows"][0]["fits_int32"] or tiles["rows"][3]["fits_int32"]:
        raise SystemExit("int32 tile guard failed")
    budgets = surplus_budget()
    real_180 = next(item for item in plans if item["bits"] == 180 and not item["complex"])
    flags = cpu_flags()
    timing = compile_and_time(real_180["n_chan"])
    if not timing.get("ran"):
        raise SystemExit("panel timing did not run: %s" % timing)
    # JSON cannot carry Python ints of modulus size inside plans. Drop the product.
    public_plans = []
    for item in plans:
        public = dict(item)
        public["product_decimal_digits"] = len(str(public.pop("product")))
        public_plans.append(public)
    payload = {
        "commit": "54765839bffeda4e8d434317632fdd450421b9d9",
        "julia_binary": False,
        "platform": platform.platform(),
        "cpu": flags,
        "stages": stages,
        "witness": witness,
        "norm_gate": gate,
        "plans": public_plans,
        "ozaki": ozaki,
        "ozaki_reconcile": recon,
        "int32_tile": tiles,
        "surplus": budgets,
        "storage_envelope_bytes": storage_envelope(),
        "reconstruction_radius": [
            quantization_radius(90, 1.0),
            quantization_radius(90, 2.0 ** 20),
        ],
        "timing": timing,
    }
    OUT.write_text(json.dumps(payload, indent=2) + "\n")
    summary = {
        "proved": stages["proved"],
        "pending": stages["pending"],
        "pending_7_13": stages["pending_stages_7_to_13"],
        "pending_14": stages["pending_stage_14"],
        "carryover": stages["prose_carryover"],
        "dec31": stages["prose_dec31"],
        "witness_exact": dangerous["exact"],
        "witness_fp64": dangerous["fp64"],
        "witness_dd": dangerous["dd"],
        "plan_180_real_channels": real_180["n_chan"],
        "plan_180_real_bits": real_180["product_bits"],
        "plan_180_complex_channels": next(
            item["n_chan"] for item in plans if item["bits"] == 180 and item["complex"]
        ),
        "plan_204_real_channels": next(
            item["n_chan"] for item in plans if item["bits"] == 204 and not item["complex"]
        ),
        "ozaki_join_beta": ozaki["join"]["beta"],
        "ozaki_join_dgemms": ozaki["join"]["dgemms_102_square"],
        "ozaki_square_106": recon["square_106"],
        "ozaki_concat_launches_102": recon["launches"],
        "ozaki_concat_launches_106": recon["launches_106"],
        "ozaki_paired_overflow": ozaki["join"]["paired_overflow"],
        "ozaki_paired_n_max": ozaki["join"]["largest_n_paired_slices_fit"],
        "pair_budget_fails_at_rounds": budgets["first_failing_rounds_at_join_real"],
        "pending_by_stage": [
            {"id": row["id"], "pending": row["pending"], "proved": row["proved"], "state": row["state"]}
            for row in stages["rows"]
        ],
    }
    # Wall-clock seconds stay in stage13_results.json. Printing them makes
    # python3 -I -B, -I -O -B, and -I -B -W error disagree on stdout.
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
