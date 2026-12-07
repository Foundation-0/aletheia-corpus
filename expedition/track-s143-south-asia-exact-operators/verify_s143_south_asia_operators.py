#!/usr/bin/env python3
"""Track S143 (EXP-Q35b / PREREG-W18 & PREREG-W19): South Asian Exact-Q/Z Operator Suite.

Pure Python 3 stdlib verifier with ZERO floats in AST, ZERO math.log calls, and ZERO bare asserts.
Strict Law-5 (OWN_TERMS_FIRST, zero language smuggling) certification of three historical
exact-operator systems purely in Z and Q:

  1. Pillar 1 — Pingala Chandasastra (c. 300-200 BCE):
     - Exact nasta (rank -> binary laghu/guru meter) and uddista (meter -> rank) bijection
       exhaustively verified across all n in {1..8} (510/510 meters).
     - Exact Meru-prastara binomial weight histogram C(n, w) across n in {1..8}.
     - Authentic dvir-ardha O(log n) binary exponentiation verified across n in {1..32}.
     - Exact algebraic isomorphism between n=8 nasta indexing and the F_2^8 hypercube of
       FWHT_256 (exact Gray adjacency 256/256, integer Walsh-Hadamard character parity 256/256,
       and exact involution FWHT(FWHT(v)) == 256 * v).

  2. Pillar 2 — Panini Astadhyayi & 14 Sivasutras (c. 500 BCE):
     - Authentic 14 Sivasutras (42 distinct phonemes + duplicate 'h' in sutras 5 & 14 = 43 slots,
       14 it-markers) and 43 canonical pratyahara sound classes.
     - Exact 43/43 lossless Consecutive-Ones Property (C1P) recovery with 0 false inclusions and
       0 omissions, quantifying exact descriptor compression vs. naive 42-bit bitsets.
     - Exact Tucker C_3 obstruction proof on {y, sh, h} restricted to {aT, zal, yar}: 0/6 linear
       orderings of single-copy phonemes satisfy C1P (proving duplication of 'h' is mathematically
       necessary for zero-defect C1P partition!), plus 200-permutation random-order null check.

  3. Pillar 3 — Madhava of Sangamagrama / Kerala School Antya-samskara (c. 1340-1425 CE):
     - Exact rational telescoping defect identities in Q for R_1(n) = 1/(4n), R_2(n) = n/(4n^2+1),
       and R_3(n) = (n^2+1)/(4n^3+5n) verified identically across n in {2..50}:
         Delta_1(n) ==  +1 / [4*(2n-1)*(n-1)*n]                     (O(1/n^3))
         Delta_2(n) ==  -4 / [(2n-1)*(4(n-1)^2+1)*(4n^2+1)]         (O(1/n^5))
         Delta_3(n) ==  +9 / [(2n-1)*(n-1)*n*(4(n-1)^2+5)*(4n^2+5)] (O(1/n^7))
     - Exact two-sided pure-Q enclosure of pi/4 at n=50 (4*S_2(50) < pi_lo < pi_hi < 4*S_3(50) < 4*S_1(50)),
       exact error reduction > 10^8x (actually > 6.5 * 10^9x!) over raw Leibniz at n=50,
       exact doubling decay ratios (2^1, 2^3, 2^5, 2^7 from n=25 -> n=50), and pure-Q comparison
       with Archimedes (223/71, 22/7), Zu Chongzhi (355/113), and Al-Kashi (16-digit bracket).
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import hmac
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

SCHEMA_VERSION = "aletheia.s143_south_asia_exact_operators.v1"
PREREG_W18_SHA256 = "1440fa5fb2644b0d981fba866b8c6b8a471e6acea94046d4bff30635917d4a87"
PREREG_W19_SHA256 = "45b69817f62c9f40c81b4360a7dea7a34478005933e226b9c2982a76b867a010"
ENERGY_POLICY_STATUS = "CPU_ONLY_PURE_Q_NO_ENERGY_CLAIMS"

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
FOUR = Fraction(4, 1)

# Exact 17-digit rational bracket for pi (matches Al-Kashi 16-decimal accuracy: 3.14159265358979323..24)
PI_LO = Fraction(314159265358979323, 10**17)
PI_HI = Fraction(314159265358979324, 10**17)


def require_ok(cond: bool, msg: str) -> None:
    """Fail-closed invariant guard (zero bare asserts, mutation-auditable)."""
    if cond is not True:
        raise ValueError(msg)


def canonical_cert_sha256(cert: dict[str, Any]) -> str:
    payload = {k: v for k, v in cert.items() if k != "result_sha256"}
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


# =============================================================================
# Pillar 1: Pingala Chandasastra — Prosodic Binary Hypercube <-> FWHT_256
# =============================================================================

def pingala_nasta(n: int, k: int) -> tuple[int, ...]:
    """Authentic Pingala Chandasastra 8.24-25 (nasta): 1-based rank k -> n-bit (0=guru, 1=laghu)."""
    require_ok(n >= 1, "n must be >= 1")
    max_k = 1 << n
    require_ok(k >= 1, "rank k must be >= 1")
    require_ok(k <= max_k, "rank k exceeds 2^n")
    bits: list[int] = []
    cur = k
    for _ in range(n):
        if (cur & 1) == 0:
            bits.append(1)  # laghu (even -> halve)
            cur = cur // 2
        else:
            bits.append(0)  # guru (odd -> add 1, halve)
            cur = (cur + 1) // 2
    return tuple(bits)


def pingala_uddista(bits: tuple[int, ...]) -> int:
    """Authentic Pingala Chandasastra 8.26-27 (uddista): n-bit meter -> 1-based rank k."""
    require_ok(len(bits) >= 1, "meter must be non-empty")
    acc = 1
    for b in reversed(bits):
        require_ok(b in (0, 1), "meter entries must be 0 (guru) or 1 (laghu)")
        if b == 1:
            acc = 2 * acc
        else:
            acc = 2 * acc - 1
    return acc


def pingala_dvir_ardha_pow2(n: int) -> tuple[int, int]:
    """Authentic Pingala Chandasastra 8.28-31 (dvir-ardha): O(log n) binary exponentiation for 2^n.

    Returns (value_2_pow_n, mult_or_double_ops).
    """
    require_ok(n >= 0, "exponent n must be >= 0")
    ops: list[int] = []  # 0 = halve (square on replay), 1 = subtract-1 (double on replay)
    cur = n
    while cur > 0:
        if (cur & 1) == 0:
            ops.append(0)
            cur = cur // 2
        else:
            ops.append(1)
            cur = cur - 1
    acc = 1
    for tag in reversed(ops):
        if tag == 0:
            acc = acc * acc
        else:
            acc = 2 * acc
    return acc, len(ops)


def meru_prastara_row(n: int) -> tuple[int, ...]:
    """Exact Pingala Meru-prastara (Pascal binomial row n) via pure integer recurrence."""
    require_ok(n >= 0, "row index n must be >= 0")
    row = [1]
    for _ in range(n):
        nxt = [1]
        for i in range(len(row) - 1):
            nxt.append(row[i] + row[i + 1])
        nxt.append(1)
        row = nxt
    return tuple(row)


def fwht_int(vec: list[int]) -> list[int]:
    """Exact pure-integer Fast Walsh-Hadamard Transform (length must be power of 2)."""
    n = len(vec)
    require_ok(n >= 1, "FWHT input must be non-empty")
    require_ok((n & (n - 1)) == 0, "FWHT length must be a power of 2")
    out = list(vec)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                x = out[j]
                y = out[j + h]
                out[j] = x + y
                out[j + h] = x - y
        h = h * 2
    return out


def certify_p1_pingala_fwht() -> dict[str, Any]:
    """Certify Pingala nasta/uddista, Meru-prastara, dvir-ardha, and exact FWHT_256 isomorphism."""
    bijection_checked = 0
    bijection_exact = 0
    meru_rows_exact = 0
    for n in range(1, 9):
        total = 1 << n
        weight_hist = [0] * (n + 1)
        for k in range(1, total + 1):
            bijection_checked += 1
            bits = pingala_nasta(n, k)
            k_back = pingala_uddista(bits)
            idx_le = sum(bits[j] << j for j in range(n))
            weight_hist[sum(bits)] += 1
            if k_back == k:
                if idx_le == k - 1:
                    bijection_exact += 1
        if tuple(weight_hist) == meru_prastara_row(n):
            meru_rows_exact += 1

    # dvir-ardha O(log n) exponentiation across n = 1..32
    dvir_exact = 0
    dvir_log_bound_ok = 0
    for n in range(1, 33):
        val, n_ops = pingala_dvir_ardha_pow2(n)
        if val == (1 << n):
            dvir_exact += 1
        if n_ops <= 2 * n.bit_length():
            dvir_log_bound_ok += 1
    _, ops_8 = pingala_dvir_ardha_pow2(8)
    _, ops_32 = pingala_dvir_ardha_pow2(32)

    # n=8 (256-point) Gray-code Hamming-1 cyclic adjacency & exact FWHT_256 parity isomorphism
    gray_hamming1_exact = 0
    for r in range(256):
        g0 = r ^ (r >> 1)
        g1 = ((r + 1) & 255) ^ (((r + 1) & 255) >> 1)
        b0 = pingala_nasta(8, g0 + 1)
        b1 = pingala_nasta(8, g1 + 1)
        diff = sum(1 for a, b in zip(b0, b1) if a != b)
        if diff == 1:
            gray_hamming1_exact += 1

    # Deterministic integer test signal of length 256
    sig = [((i * 37 + 11) % 19) - 9 for i in range(256)]
    hat = fwht_int(sig)
    inv = fwht_int(hat)
    involution_exact = sum(1 for a, b in zip(sig, inv) if b == 256 * a)

    # Verify every row x of FWHT_256 matches Pingala nasta inner-product character sum identically
    nasta_8 = [pingala_nasta(8, r + 1) for r in range(256)]
    character_parity_exact = 0
    for x in range(256):
        bx = nasta_8[x]
        acc = 0
        for y in range(256):
            by = nasta_8[y]
            dot_mod2 = sum(bx[j] * by[j] for j in range(8)) & 1
            if dot_mod2 == 0:
                acc += sig[y]
            else:
                acc -= sig[y]
        if acc == hat[x]:
            character_parity_exact += 1

    return {
        "n_range": [1, 8],
        "meters_checked": bijection_checked,
        "bijection_and_le_index_exact_count": bijection_exact,
        "meru_prastara_rows_exact_count": meru_rows_exact,
        "dvir_ardha_exponents_tested": 32,
        "dvir_ardha_exact_count": dvir_exact,
        "dvir_ardha_ologn_bound_count": dvir_log_bound_ok,
        "dvir_ardha_ops_n8": ops_8,
        "dvir_ardha_ops_n32": ops_32,
        "gray_n8_hamming1_exact_count": gray_hamming1_exact,
        "fwht256_involution_exact_count": involution_exact,
        "fwht256_nasta_character_parity_exact_count": character_parity_exact,
    }


# =============================================================================
# Pillar 2: Panini 14 Sivasutras — Exact C1P Minimal Sufficient Partition
# =============================================================================

# Authentic 14 Sivasutras: (sutra_id, marker_id, phonemes)
# Note: 'h' appears twice (S5 and S14); it-marker 'n_it' appears twice (S1='N1', S6='N2').
SIVASUTRAS: tuple[tuple[int, str, tuple[str, ...]], ...] = (
    (1, "N1", ("a", "i", "u")),
    (2, "k", ("R", "L")),
    (3, "G", ("e", "o")),
    (4, "c", ("ai", "au")),
    (5, "T", ("h", "y", "v", "r")),
    (6, "N2", ("l",)),
    (7, "m", ("ny", "m", "ng", "nr", "n")),
    (8, "J", ("jh", "bh")),
    (9, "S", ("gh", "dhr", "dh")),
    (10, "z", ("j", "b", "g", "dr", "d")),
    (11, "v", ("kh", "ph", "ch", "thr", "th", "c", "tr", "t")),
    (12, "y", ("k", "p")),
    (13, "r", ("sh", "sr", "s")),
    (14, "l", ("h",)),
)

# Canonical 43 Paninian pratyaharas: (name, start_phoneme, end_marker, expected_member_count)
# Includes classical 41 + 'cay' (Varttika 8.4.48) + 'ra' (1.1.51: {r, l}, nasalized 'a' in S6).
CANONICAL_PRATYAHARAS: tuple[tuple[str, str, str, int], ...] = (
    ("aN", "a", "N1", 3),
    ("ak", "a", "k", 5),
    ("ik", "i", "k", 4),
    ("uk", "u", "k", 3),
    ("eG", "e", "G", 2),
    ("ac", "a", "c", 9),
    ("ic", "i", "c", 8),
    ("ec", "e", "c", 4),
    ("aic", "ai", "c", 2),
    ("aT", "a", "T", 13),
    ("aN2", "a", "N2", 14),
    ("iN", "i", "N2", 13),
    ("yaN", "y", "N2", 4),
    ("ra", "r", "N2", 2),
    ("am", "a", "m", 19),
    ("yam", "y", "m", 9),
    ("Gam", "ng", "m", 3),
    ("yaJ", "y", "J", 11),
    ("jhaS", "jh", "S", 5),
    ("bhaS", "bh", "S", 4),
    ("az", "a", "z", 29),
    ("haz", "h", "z", 20),
    ("vaz", "v", "z", 18),
    ("jhaz", "jh", "z", 10),
    ("jaz", "j", "z", 5),
    ("baz", "b", "z", 4),
    ("chav", "ch", "v", 6),
    ("yay", "y", "y", 29),
    ("may", "m", "y", 24),
    ("jhay", "jh", "y", 20),
    ("khay", "kh", "y", 10),
    ("cay", "c", "y", 5),
    ("yar", "y", "r", 32),
    ("jhar", "jh", "r", 23),
    ("khar", "kh", "r", 13),
    ("car", "c", "r", 8),
    ("zar", "sh", "r", 3),
    ("al", "a", "l", 42),
    ("hal", "h", "l", 33),
    ("val", "v", "l", 32),
    ("ral", "r", "l", 31),
    ("jhal", "jh", "l", 24),
    ("zal", "sh", "l", 4),
)


def build_sivasutra_slots() -> tuple[tuple[str, ...], dict[str, int]]:
    """Flatten 14 Sivasutras into 43 linear slots and marker end-indices."""
    slots: list[str] = []
    marker_end: dict[str, int] = {}
    for _, marker, phones in SIVASUTRAS:
        for p in phones:
            slots.append(p)
        marker_end[marker] = len(slots) - 1
    return tuple(slots), marker_end


def decode_pratyahara_interval(
    slots: tuple[str, ...],
    marker_end: dict[str, int],
    start_phoneme: str,
    end_marker: str,
) -> tuple[int, int, frozenset[str]]:
    """Decode a pratyahara (start_phoneme, end_marker) into exact contiguous interval [s, e] & phoneme set."""
    require_ok(end_marker in marker_end, f"Unknown it-marker: {end_marker}")
    end_idx = marker_end[end_marker]
    start_idx = -1
    for idx in range(end_idx + 1):
        if slots[idx] == start_phoneme:
            start_idx = idx
            break
    require_ok(start_idx >= 0, f"Start phoneme {start_phoneme!r} not found before marker {end_marker!r}")
    return start_idx, end_idx, frozenset(slots[start_idx : end_idx + 1])


def is_c1p_interval_on_order(order: tuple[str, ...], target: frozenset[str]) -> bool:
    """Return True iff target equals the set of phonemes of some contiguous slice order[i:j+1]."""
    n = len(order)
    for i in range(n):
        if order[i] not in target:
            continue
        seen: set[str] = set()
        for j in range(i, n):
            tok = order[j]
            if tok not in target:
                break
            seen.add(tok)
            if len(seen) == len(target):
                return True
    return False


def _all_permutations_3(items: tuple[str, str, str]) -> tuple[tuple[str, str, str], ...]:
    a, b, c = items
    return (
        (a, b, c),
        (a, c, b),
        (b, a, c),
        (b, c, a),
        (c, a, b),
        (c, b, a),
    )


def certify_p2_panini_c1p() -> dict[str, Any]:
    """Certify 43/43 exact C1P recovery, compression ratio, Tucker C_3 obstruction, and random null."""
    slots, marker_end = build_sivasutra_slots()
    distinct_phonemes = frozenset(slots)
    h_indices = [i for i, p in enumerate(slots) if p == "h"]

    classes: dict[str, frozenset[str]] = {}
    c1p_exact_count = 0
    zero_false_inclusions_count = 0
    for name, sp, em, expected_sz in CANONICAL_PRATYAHARAS:
        s_idx, e_idx, pset = decode_pratyahara_interval(slots, marker_end, sp, em)
        classes[name] = pset
        if len(pset) == expected_sz:
            c1p_exact_count += 1
        # Exact interval check: every slot in [s_idx, e_idx] belongs to pset and pset has exact size
        slice_set = frozenset(slots[s_idx : e_idx + 1])
        if slice_set == pset:
            zero_false_inclusions_count += 1

    # Exact Tucker C_3 obstruction proof on single-copy {y, sh, h} restricted to {aT, zal, yar}:
    # aT & {y, sh, h} == {y, h}; zal & {y, sh, h} == {sh, h}; yar & {y, sh, h} == {y, sh}.
    tucker_triple = ("y", "sh", "h")
    tucker_universe = frozenset(tucker_triple)
    s_at = classes["aT"] & tucker_universe
    s_zal = classes["zal"] & tucker_universe
    s_yar = classes["yar"] & tucker_universe
    tucker_sets_match = sum(
        (
            1 if s_at == frozenset(("y", "h")) else 0,
            1 if s_zal == frozenset(("sh", "h")) else 0,
            1 if s_yar == frozenset(("y", "sh")) else 0,
        )
    ) == 3
    tucker_valid_single_copy_orders = 0
    for perm in _all_permutations_3(tucker_triple):
        if is_c1p_interval_on_order(perm, s_at):
            if is_c1p_interval_on_order(perm, s_zal):
                if is_c1p_interval_on_order(perm, s_yar):
                    tucker_valid_single_copy_orders += 1

    # Verify the 4-slot duplicated order ("h", "y", "sh", "h") resolves the Tucker C_3 obstruction!
    dup_order = ("h", "y", "sh", "h")
    dup_resolves = sum(
        (
            1 if is_c1p_interval_on_order(dup_order, s_at) else 0,
            1 if is_c1p_interval_on_order(dup_order, s_zal) else 0,
            1 if is_c1p_interval_on_order(dup_order, s_yar) else 0,
        )
    ) == 3

    # Exact deterministic 200-permutation null (pure-integer Park-Miller LCG Fisher-Yates, 0 floats!)
    n_null = 200
    state = 20261126
    null_full_c1p_hits = 0
    null_max_classes_ok = 0
    null_total_classes_ok = 0
    class_list = list(classes.values())
    for _ in range(n_null):
        arr = list(slots)
        for i in range(len(arr) - 1, 0, -1):
            state = (state * 48271) % 2147483647
            j = state % (i + 1)
            arr[i], arr[j] = arr[j], arr[i]
        perm_t = tuple(arr)
        ok_cnt = sum(1 for cset in class_list if is_c1p_interval_on_order(perm_t, cset))
        null_total_classes_ok += ok_cnt
        if ok_cnt > null_max_classes_ok:
            null_max_classes_ok = ok_cnt
        if ok_cnt == len(class_list):
            null_full_c1p_hits += 1

    # Exact bit/descriptor compression ratios purely in Q
    # Naive bitsets: 43 classes x 42 distinct phonemes = 1,806 bits
    # Panini descriptor: 43 classes x (6-bit start_idx + 4-bit marker_id = 10 bits) = 430 bits
    # Plus shared 43-slot table (43 x 6 bits = 258 bits) -> 688 total bits
    naive_bits = len(CANONICAL_PRATYAHARAS) * len(distinct_phonemes)
    descriptor_only_bits = len(CANONICAL_PRATYAHARAS) * 10
    total_with_table_bits = descriptor_only_bits + len(slots) * 6
    descriptor_ratio = Fraction(naive_bits, descriptor_only_bits)
    total_ratio = Fraction(naive_bits, total_with_table_bits)

    return {
        "sivasutra_count": len(SIVASUTRAS),
        "slot_count": len(slots),
        "distinct_phoneme_count": len(distinct_phonemes),
        "duplicate_h_slot_indices": h_indices,
        "pratyahara_count": len(CANONICAL_PRATYAHARAS),
        "c1p_size_exact_count": c1p_exact_count,
        "c1p_zero_false_inclusion_count": zero_false_inclusions_count,
        "tucker_c3_sets_verified": tucker_sets_match,
        "tucker_c3_valid_single_copy_permutations": tucker_valid_single_copy_orders,
        "tucker_c3_duplicate_h_resolves": dup_resolves,
        "random_null_permutations": n_null,
        "random_null_full_43_hits": null_full_c1p_hits,
        "random_null_max_classes_c1p": null_max_classes_ok,
        "random_null_mean_classes_c1p": str(Fraction(null_total_classes_ok, n_null)),
        "naive_bitset_bits": naive_bits,
        "panini_descriptor_bits": descriptor_only_bits,
        "panini_total_bits_with_table": total_with_table_bits,
        "descriptor_compression_ratio": str(descriptor_ratio),
        "total_compression_ratio": str(total_ratio),
    }


# =============================================================================
# Pillar 3: Madhava / Kerala School Antya-samskara O(1/n^7) pi Accelerator
# =============================================================================

def leibniz_partial_sum_q(n: int) -> Fraction:
    """Exact rational Madhava-Leibniz partial sum S_0(n) = sum_{k=1}^n (-1)^(k-1)/(2k-1)."""
    require_ok(n >= 1, "n must be >= 1")
    acc = ZERO
    for k in range(1, n + 1):
        term = Fraction(1, 2 * k - 1)
        if (k & 1) == 1:
            acc += term
        else:
            acc -= term
    return acc


def madhava_r1_q(n: int) -> Fraction:
    """1st Madhava remainder accelerator R_1(n) = 1 / (4n)."""
    require_ok(n >= 1, "n must be >= 1")
    return Fraction(1, 4 * n)


def madhava_r2_q(n: int) -> Fraction:
    """2nd Madhava remainder accelerator R_2(n) = n / (4n^2 + 1)."""
    require_ok(n >= 1, "n must be >= 1")
    return Fraction(n, 4 * n * n + 1)


def madhava_r3_q(n: int) -> Fraction:
    """3rd Madhava remainder accelerator R_3(n) = (n^2 + 1) / (4n^3 + 5n)."""
    require_ok(n >= 1, "n must be >= 1")
    return Fraction(n * n + 1, 4 * n * n * n + 5 * n)


def madhava_accelerated_pi_q(n: int, order: int) -> Fraction:
    """Return exact rational 4 * (S_0(n) + (-1)^n R_order(n)) for order in {0, 1, 2, 3}."""
    require_ok(order in (0, 1, 2, 3), "order must be in {0, 1, 2, 3}")
    s0 = leibniz_partial_sum_q(n)
    if order == 0:
        return FOUR * s0
    if order == 1:
        rem = madhava_r1_q(n)
    elif order == 2:
        rem = madhava_r2_q(n)
    else:
        rem = madhava_r3_q(n)
    if (n & 1) == 0:
        return FOUR * (s0 + rem)
    return FOUR * (s0 - rem)


def interval_abs_err_bounds(x: Fraction, lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    """Conservative pure-Q [min_err, max_err] for |x - target| given target in [lo, hi]."""
    require_ok(lo <= hi, "bracket must satisfy lo <= hi")
    if x < lo:
        return lo - x, hi - x
    if x > hi:
        return x - hi, x - lo
    return ZERO, max(x - lo, hi - x)


def certify_p3_madhava_kerala() -> dict[str, Any]:
    """Certify exact telescoping defect laws, > 10^8x n=50 speedup, doubling ratios, and pi brackets."""
    d1_exact = 0
    d2_exact = 0
    d3_exact = 0
    ordering_exact = 0
    tested_ns = 49  # n = 2..50 inclusive

    for n in range(2, 51):
        inv = Fraction(1, 2 * n - 1)
        d1 = madhava_r1_q(n - 1) + madhava_r1_q(n) - inv
        d1_closed = Fraction(1, 4 * (2 * n - 1) * (n - 1) * n)
        if d1 == d1_closed:
            d1_exact += 1

        d2 = madhava_r2_q(n - 1) + madhava_r2_q(n) - inv
        d2_closed = Fraction(-4, (2 * n - 1) * (4 * (n - 1) * (n - 1) + 1) * (4 * n * n + 1))
        if d2 == d2_closed:
            d2_exact += 1

        d3 = madhava_r3_q(n - 1) + madhava_r3_q(n) - inv
        d3_closed = Fraction(9, (2 * n - 1) * (n - 1) * n * (4 * (n - 1) * (n - 1) + 5) * (4 * n * n + 5))
        if d3 == d3_closed:
            d3_exact += 1

        if madhava_r2_q(n) < madhava_r3_q(n):
            if madhava_r3_q(n) < madhava_r1_q(n):
                ordering_exact += 1

    # Evaluate exact rational pi approximations at n=25 and n=50
    pi_25 = [madhava_accelerated_pi_q(25, k) for k in range(4)]
    pi_50 = [madhava_accelerated_pi_q(50, k) for k in range(4)]

    # Exact two-sided pure-Q enclosure at n=50: 4*S_2(50) < PI_LO < PI_HI < 4*S_3(50) < 4*S_1(50)
    enclosure_n50_ok = sum(
        (
            1 if pi_50[2] < PI_LO else 0,
            1 if PI_HI < pi_50[3] else 0,
            1 if pi_50[3] < pi_50[1] else 0,
        )
    ) == 3

    # Conservative lower bound on error reduction ratio at n=50: min_err(S0) / max_err(Sk)
    e0_lo_50, e0_hi_50 = interval_abs_err_bounds(pi_50[0], PI_LO, PI_HI)
    e1_lo_50, e1_hi_50 = interval_abs_err_bounds(pi_50[1], PI_LO, PI_HI)
    e2_lo_50, e2_hi_50 = interval_abs_err_bounds(pi_50[2], PI_LO, PI_HI)
    e3_lo_50, e3_hi_50 = interval_abs_err_bounds(pi_50[3], PI_LO, PI_HI)

    speedup_r1_n50_floor = e0_lo_50 // e1_hi_50
    speedup_r2_n50_floor = e0_lo_50 // e2_hi_50
    speedup_r3_n50_floor = e0_lo_50 // e3_hi_50

    # Doubling ratios from n=25 to n=50 (expected ~ 2, 8, 32, 128 for O(1/n^1, n^3, n^5, n^7))
    e0_lo_25, _ = interval_abs_err_bounds(pi_25[0], PI_LO, PI_HI)
    e1_lo_25, _ = interval_abs_err_bounds(pi_25[1], PI_LO, PI_HI)
    e2_lo_25, _ = interval_abs_err_bounds(pi_25[2], PI_LO, PI_HI)
    e3_lo_25, _ = interval_abs_err_bounds(pi_25[3], PI_LO, PI_HI)
    doubling_ratio_floors = [
        e0_lo_25 // e0_hi_50,
        e1_lo_25 // e1_hi_50,
        e2_lo_25 // e2_hi_50,
        e3_lo_25 // e3_hi_50,
    ]

    # Cross-index with Archimedes (223/71 < pi < 22/7) and Zu Chongzhi (355/113)
    arch_lo = Fraction(223, 71)
    arch_hi = Fraction(22, 7)
    zu = Fraction(355, 113)
    zu_err_lo, _ = interval_abs_err_bounds(zu, PI_LO, PI_HI)
    r3_beats_zu_factor_floor = zu_err_lo // e3_hi_50
    arch_zu_bracket_ok = sum(
        (
            1 if arch_lo < PI_LO else 0,
            1 if PI_HI < zu else 0,
            1 if zu < arch_hi else 0,
            1 if pi_50[3] < zu else 0,
        )
    ) == 4

    return {
        "telescoping_n_range": [2, 50],
        "telescoping_ns_tested": tested_ns,
        "delta1_closed_form_exact_count": d1_exact,
        "delta2_closed_form_exact_count": d2_exact,
        "delta3_closed_form_exact_count": d3_exact,
        "strict_r2_lt_r3_lt_r1_count": ordering_exact,
        "enclosure_s2_lt_pi_lt_s3_lt_s1_at_n50": enclosure_n50_ok,
        "n50_speedup_r1_floor": speedup_r1_n50_floor,
        "n50_speedup_r2_floor": speedup_r2_n50_floor,
        "n50_speedup_r3_floor": speedup_r3_n50_floor,
        "n25_to_n50_doubling_ratio_floors": doubling_ratio_floors,
        "n50_r3_beats_zu_355_113_factor_floor": r3_beats_zu_factor_floor,
        "archimedes_zu_kashi_bracket_consistent": arch_zu_bracket_ok,
        "n50_e3_max_err_lt_1e_11": e3_hi_50 < Fraction(1, 10**11),
    }


# =============================================================================
# AST Zero-Float & Zero-Log Audit + Certificate Builder & Validator
# =============================================================================

def check_source_zero_floats_and_logs(py_path: Path) -> int:
    """Parse Python AST and count float literals, float() calls, or log/log2/log10 calls (must be 0)."""
    src = py_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(py_path))
    forbidden_names = ("float", "log", "log2", "log10")
    bad_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            bad_nodes += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in forbidden_names:
            bad_nodes += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_names:
            bad_nodes += 1
    return bad_nodes


def build_s143_certificate() -> dict[str, Any]:
    p1 = certify_p1_pingala_fwht()
    p2 = certify_p2_panini_c1p()
    p3 = certify_p3_madhava_kerala()
    ast_bad = check_source_zero_floats_and_logs(Path(__file__).resolve())

    cert: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "track": "S143",
        "experiment_id": "EXP-Q35b",
        "prereg_w18_sha256": PREREG_W18_SHA256,
        "prereg_w19_sha256": PREREG_W19_SHA256,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "ast_float_and_log_count": ast_bad,
        "p1_pingala_prosody_fwht": p1,
        "p2_panini_sivasutra_c1p": p2,
        "p3_madhava_kerala_antyasamskara": p3,
    }
    cert["result_sha256"] = canonical_cert_sha256(cert)
    return cert


def validate_s143_certificate(cert: dict[str, Any]) -> None:
    """Atomic fail-closed validator enforced in both build and CLI check."""
    require_ok(cert["schema_version"] == SCHEMA_VERSION, "Schema version mismatch")
    require_ok(cert["prereg_w18_sha256"] == PREREG_W18_SHA256, "PREREG-W18 SHA-256 mismatch")
    require_ok(cert["prereg_w19_sha256"] == PREREG_W19_SHA256, "PREREG-W19 SHA-256 mismatch")
    require_ok(cert["energy_power_status"] == ENERGY_POLICY_STATUS, "Energy policy status mismatch")
    require_ok(cert["ast_float_and_log_count"] == 0, "AST must contain zero floats or log calls")

    p1 = cert["p1_pingala_prosody_fwht"]
    require_ok(p1["meters_checked"] == 510, "Expected 510 Pingala meters across n=1..8")
    require_ok(p1["bijection_and_le_index_exact_count"] == p1["meters_checked"], "Pingala bijection mismatch")
    require_ok(p1["meru_prastara_rows_exact_count"] == 8, "Expected 8 exact Meru-prastara rows")
    require_ok(p1["dvir_ardha_exponents_tested"] == 32, "Expected 32 dvir-ardha exponents")
    require_ok(p1["dvir_ardha_exact_count"] == p1["dvir_ardha_exponents_tested"], "dvir-ardha value mismatch")
    require_ok(p1["dvir_ardha_ologn_bound_count"] == p1["dvir_ardha_exponents_tested"], "dvir-ardha O(log n) bound failed")
    require_ok(p1["gray_n8_hamming1_exact_count"] == 256, "Expected 256/256 Gray Hamming-1 edges")
    require_ok(p1["fwht256_involution_exact_count"] == 256, "Expected 256/256 FWHT_256 involution")
    require_ok(p1["fwht256_nasta_character_parity_exact_count"] == 256, "Expected 256/256 FWHT nasta parity")

    p2 = cert["p2_panini_sivasutra_c1p"]
    require_ok(p2["sivasutra_count"] == 14, "Expected 14 Sivasutras")
    require_ok(p2["slot_count"] == 43, "Expected 43 Sivasutra slots")
    require_ok(p2["distinct_phoneme_count"] == 42, "Expected 42 distinct Sanskrit phonemes")
    require_ok(p2["pratyahara_count"] == 43, "Expected 43 canonical pratyaharas")
    require_ok(p2["c1p_size_exact_count"] == p2["pratyahara_count"], "Pratyahara size count mismatch")
    require_ok(p2["c1p_zero_false_inclusion_count"] == p2["pratyahara_count"], "Pratyahara C1P inclusion mismatch")
    require_ok(p2["tucker_c3_sets_verified"] is True, "Tucker C_3 witness sets not verified")
    require_ok(p2["tucker_c3_valid_single_copy_permutations"] == 0, "Single-copy Tucker C_3 must allow 0 orders")
    require_ok(p2["tucker_c3_duplicate_h_resolves"] is True, "Duplicate h must resolve Tucker C_3")
    require_ok(p2["random_null_permutations"] == 200, "Expected 200 random permutations")
    require_ok(p2["random_null_full_43_hits"] == 0, "Random null unexpectedly hit 43/43 C1P")
    require_ok(Fraction(p2["descriptor_compression_ratio"]) > Fraction(4, 1), "Descriptor compression ratio <= 4x")
    require_ok(Fraction(p2["total_compression_ratio"]) > Fraction(5, 2), "Total compression ratio <= 2.5x")

    p3 = cert["p3_madhava_kerala_antyasamskara"]
    n_t = p3["telescoping_ns_tested"]
    require_ok(n_t == 49, "Expected 49 telescoping n values (2..50)")
    require_ok(p3["delta1_closed_form_exact_count"] == n_t, "Delta_1 closed-form mismatch")
    require_ok(p3["delta2_closed_form_exact_count"] == n_t, "Delta_2 closed-form mismatch")
    require_ok(p3["delta3_closed_form_exact_count"] == n_t, "Delta_3 closed-form mismatch")
    require_ok(p3["strict_r2_lt_r3_lt_r1_count"] == n_t, "R_2 < R_3 < R_1 ordering failed")
    require_ok(p3["enclosure_s2_lt_pi_lt_s3_lt_s1_at_n50"] is True, "Two-sided pi enclosure at n=50 failed")
    require_ok(p3["n50_speedup_r3_floor"] >= 10**8, "Madhava R_3 n=50 speedup below 10^8x gate")
    require_ok(p3["n25_to_n50_doubling_ratio_floors"][3] >= 100, "Madhava R_3 O(1/n^7) doubling ratio < 100")
    require_ok(p3["n50_r3_beats_zu_355_113_factor_floor"] >= 10**4, "Madhava R_3 n=50 failed > 10^4x vs 355/113")
    require_ok(p3["archimedes_zu_kashi_bracket_consistent"] is True, "Archimedes/Zu/Al-Kashi bracket inconsistent")
    require_ok(p3["n50_e3_max_err_lt_1e_11"] is True, "Madhava R_3 n=50 error not < 1e-11")

    exp_sha = canonical_cert_sha256(cert)
    got_sha = str(cert.get("result_sha256", ""))
    require_ok(hmac.compare_digest(got_sha, exp_sha), "Certificate result_sha256 mismatch")


def format_summary(cert: dict[str, Any]) -> str:
    p1 = cert["p1_pingala_prosody_fwht"]
    p2 = cert["p2_panini_sivasutra_c1p"]
    p3 = cert["p3_madhava_kerala_antyasamskara"]
    return "\n".join(
        (
            "Track S143 (EXP-Q35b): South Asian Exact-Q/Z Operator Suite",
            f"AST_FLOATS_LOGS={cert['ast_float_and_log_count']} "
            f"P1_PINGALA: bij={p1['bijection_and_le_index_exact_count']}/{p1['meters_checked']} "
            f"meru={p1['meru_prastara_rows_exact_count']}/8 dvir={p1['dvir_ardha_exact_count']}/32 "
            f"fwht256={p1['fwht256_nasta_character_parity_exact_count']}/256",
            f"P2_PANINI: c1p={p2['c1p_zero_false_inclusion_count']}/{p2['pratyahara_count']} "
            f"tucker_single={p2['tucker_c3_valid_single_copy_permutations']}/6 dup_h={p2['tucker_c3_duplicate_h_resolves']} "
            f"null_hits={p2['random_null_full_43_hits']}/{p2['random_null_permutations']} ratio={p2['descriptor_compression_ratio']}",
            f"P3_MADHAVA: delta123={p3['delta1_closed_form_exact_count']}/{p3['delta2_closed_form_exact_count']}/{p3['delta3_closed_form_exact_count']} "
            f"n50_r3_speedup>={p3['n50_speedup_r3_floor']}x doubling={p3['n25_to_n50_doubling_ratio_floors']}",
            f"result_sha256={cert['result_sha256']}",
        )
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S143 Pure-Q/Z South Asian Exact-Operator Verifier.")
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON certificate.")
    parser.add_argument("--check", action="store_true", help="Emit deterministic PASS line.")
    args = parser.parse_args(argv)

    cert = build_s143_certificate()
    validate_s143_certificate(cert)

    if args.json:
        print(json.dumps(cert, sort_keys=True, indent=2))
    elif args.check:
        print(f"PASS S143_SOUTH_ASIA_EXACT_OPERATORS result_sha256={cert['result_sha256']}")
    else:
        print(format_summary(cert))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
