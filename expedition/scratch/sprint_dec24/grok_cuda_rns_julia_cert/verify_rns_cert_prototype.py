"""Exact RNS certificate checks. Integer core only.

The receipt is deterministic. It uses no floating-point values, no true
division, and no assertions. Three interpreter modes must print the same text.
"""

from __future__ import annotations

import ast
import json
import math
import sys
from pathlib import Path


HF_TREE = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/"
    "buckmaster_thread_lpi491/papers/hf_tree.json"
)

PARTS = (
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    195_000_000_000,
    192_896_250_880,
)
PORT_FILES = 75799
HOLD_FILES = 1334
MODEL_FILES = 2548
TOTAL_FILES = 80670
CELLS = 2548
LEVEL = 78
K_PARAMS = 48

# Representative coercive mesh plus a finite-rank port. Sizes are small
# enough that every product is formed twice, once in integers and once in RNS.
MESH_N = 48
PORT_M = 36
RANK = 4
CHEB_DEGREE = 8
CHEB_KEEP = 3
DOT_J = 64
SIGNIFICAND_BITS = 40


def fail(message):
    sys.stdout.write("FAIL %s\n" % message)
    raise SystemExit(1)


def need(condition, message):
    if not condition:
        fail(message)


def egcd(a, b):
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def mod_inv(a, m):
    g, x, _y = egcd(a % m, m)
    need(g == 1, "modulus is not invertible")
    return x % m


def crt(residues, moduli):
    total = 0
    product = 1
    for residue, modulus in zip(residues, moduli):
        product *= modulus
    for residue, modulus in zip(residues, moduli):
        part = product // modulus
        total += (residue % modulus) * part * mod_inv(part, modulus)
    return total % product, product


def balanced(value, product):
    value %= product
    if value > product // 2:
        value -= product
    return value


def primes_upto(limit):
    sieve = [1] * (limit + 1)
    sieve[0] = 0
    sieve[1] = 0
    p = 2
    while p * p <= limit:
        if sieve[p]:
            for multiple in range(p * p, limit + 1, p):
                sieve[multiple] = 0
        p += 1
    return [i for i in range(limit + 1) if sieve[i]]


def moduli_for(bound):
    """Shortest prefix of primes whose product exceeds 2 * bound."""
    chosen = []
    product = 1
    for prime in primes_upto(4096):
        chosen.append(prime)
        product *= prime
        if product > 2 * bound:
            return chosen, product
    fail("prime table is shorter than the bound")
    return chosen, product


def rns_dot(left, right, moduli):
    residues = []
    for modulus in moduli:
        total = 0
        for a, b in zip(left, right):
            total = (total + (a % modulus) * (b % modulus)) % modulus
        residues.append(total)
    value, product = crt(residues, moduli)
    return balanced(value, product), product


def rns_matvec(rows, vector, moduli):
    return [rns_dot(row, vector, moduli)[0] for row in rows]


def scaled_chebyshev(degree, numerator, denominator):
    """Integer U_k = T_k(numerator/denominator) * denominator^k."""
    if degree == 0:
        return 1
    previous, current = 1, numerator
    if degree == 1:
        return current
    den2 = denominator * denominator
    for _k in range(2, degree + 1):
        previous, current = current, 2 * numerator * current - den2 * previous
    return current


def weight_numerators(coefficients, degree_limit):
    denominator = MESH_N - 1
    width = CHEB_DEGREE
    values = []
    for index in range(MESH_N):
        numerator = 2 * index - denominator
        total = 0
        for degree in range(degree_limit + 1):
            total += (
                coefficients[degree]
                * scaled_chebyshev(degree, numerator, denominator)
                * denominator ** (width - degree)
            )
        values.append(total)
    return values


def build_weight():
    # Constant and low modes carry the weight. Degrees above CHEB_KEEP are a small tail.
    coefficients = (1000, 0, -20, 8, 0, -1, 0, 0, 1)
    need(len(coefficients) == CHEB_DEGREE + 1, "coefficient length")
    full = weight_numerators(coefficients, CHEB_DEGREE)
    kept = weight_numerators(coefficients, CHEB_KEEP)
    residual = [full[j] - kept[j] for j in range(MESH_N)]
    need(min(full) >= 1, "mesh weight is not coercive")
    epsilon = max(abs(value) for value in residual)
    return full, kept, residual, epsilon


def build_factors():
    left = []
    right = []
    for i in range(MESH_N):
        left.append([((i + 3) * (s + 1) * 5 + 7) % 19 - 9 for s in range(RANK)])
    for j in range(PORT_M):
        right.append([((j + 1) * (s + 5) * 3 + 4) % 17 - 8 for s in range(RANK)])
    return left, right


def dense_from_factors(left, right):
    rows = []
    for i in range(MESH_N):
        row = []
        for j in range(PORT_M):
            total = 0
            for s in range(RANK):
                total += left[i][s] * right[j][s]
            row.append(total)
        rows.append(row)
    return rows


def gram_diagonal(weight, left):
    """Square coercive-plus-rank matrix diag(weight) + L L^T, using the port's left factor."""
    rows = []
    for i in range(MESH_N):
        row = []
        for j in range(MESH_N):
            total = weight[i] if i == j else 0
            for s in range(RANK):
                total += left[i][s] * left[j][s]
            row.append(total)
        rows.append(row)
    return rows


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def matvec(rows, vector):
    return [dot(row, vector) for row in rows]


def bilinear(rows, vector):
    return dot(vector, matvec(rows, vector))


def compressed_bilinear(weight, left, vector):
    diagonal = dot(weight, [value * value for value in vector])
    projected = []
    for s in range(RANK):
        column = [left[i][s] for i in range(MESH_N)]
        projected.append(dot(column, vector))
    return diagonal + dot(projected, projected)


def compressed_port_matvec(left, right, vector):
    projected = []
    for s in range(RANK):
        column = [right[j][s] for j in range(PORT_M)]
        projected.append(dot(column, vector))
    out = []
    for i in range(MESH_N):
        total = 0
        for s in range(RANK):
            total += left[i][s] * projected[s]
        out.append(total)
    return out


def max_abs(values):
    return max(abs(value) for value in values)


def coprime_descending(candidates, count, avoid=()):
    kept = []
    for number in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(number, other) == 1 for other in avoid) and all(
            math.gcd(number, other) == 1 for other in kept
        ):
            kept.append(number)
    return kept


def has_root_of_minus_one(number):
    return any((x * x + 1) % number == 0 for x in range(number))


def prefix_product(moduli, count):
    product = 1
    for modulus in moduli[:count]:
        product *= modulus
    return product


REAL_MODULI = coprime_descending(range(256, 1, -1), 40)
SPLIT_MODULI = coprime_descending(
    [n for n in range(255, 2, -2) if has_root_of_minus_one(n)], 22
)
INERT_MODULI = coprime_descending(range(256, 1, -1), 18, avoid=SPLIT_MODULI)


def choose_moduli(bits, complex_):
    need_product = 2 ** (bits + 9) + 2 ** (bits - 11)
    if not complex_:
        for count in range(len(REAL_MODULI) + 1):
            if prefix_product(REAL_MODULI, count) >= need_product:
                return [(p, 0) for p in REAL_MODULI[:count]]
        fail("real modulus table is short")
    admissible = []
    for a in range(len(SPLIT_MODULI) + 1):
        for b in range(len(INERT_MODULI) + 1):
            product = prefix_product(SPLIT_MODULI, a) * prefix_product(INERT_MODULI, b)
            if product >= need_product:
                admissible.append((2 * a + 3 * b, a, b))
    need(admissible, "complex modulus table is short")
    _channels, a, b = min(admissible)
    return [(p, 1) for p in SPLIT_MODULI[:a]] + [(p, 2) for p in INERT_MODULI[:b]]


def plan_channels(bits, complex_):
    moduli = choose_moduli(bits, complex_)
    product = 1
    channels = 0
    for modulus, kind in moduli:
        product *= modulus
        channels += kind + 1
    return len(moduli), channels, product


def sum_of_two_squares_for_minus_one(prime):
    for a in range(prime):
        aa = (a * a) % prime
        for b in range(prime):
            if (aa + b * b + 1) % prime == 0:
                return a, b
    return None


def quaternion_multiply(left, right):
    w1, x1, y1, z1 = left
    w2, x2, y2, z2 = right
    return (
        w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
        w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
        w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
        w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
    )


def quaternion_matrix(quat, root, prime):
    w, x, y, z = quat
    a, b = root
    return (
        (
            (w + a * x - b * z) % prime,
            (b * x + y + a * z) % prime,
        ),
        (
            (b * x - y + a * z) % prime,
            (w - a * x + b * z) % prime,
        ),
    )


def matrix_multiply(left, right, prime):
    return (
        (
            (left[0][0] * right[0][0] + left[0][1] * right[1][0]) % prime,
            (left[0][0] * right[0][1] + left[0][1] * right[1][1]) % prime,
        ),
        (
            (left[1][0] * right[0][0] + left[1][1] * right[1][0]) % prime,
            (left[1][0] * right[0][1] + left[1][1] * right[1][1]) % prime,
        ),
    )


def source_is_integer_only(path):
    tree = ast.parse(path.read_text(encoding="utf-8"), filename="verifier")
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            return 0
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            return 0
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            return 0
        if isinstance(node, ast.Constant) and isinstance(node.value, complex):
            return 0
    return 1


def archive_bytes():
    tree = json.loads(HF_TREE.read_text(encoding="utf-8"))
    by_name = {}
    for entry in tree:
        by_name[entry["path"]] = entry["size"]
    part_sum = 0
    for index, expected in enumerate(PARTS):
        name = "alpha1.tar.part%02d" % index
        need(by_name[name] == expected, "tar part size drifted")
        part_sum += expected
    small = by_name[".gitattributes"] + by_name["README.md"] + by_name["SHA256SUMS.parts"]
    need(sum(by_name.values()) == part_sum + small, "tree sum")
    need(len(by_name) == 10, "hf_tree.json is no longer 10 files")
    return part_sum, small


def main():
    need(source_is_integer_only(Path(__file__)), "verifier source is not integer-only")
    lines = []

    def emit(key, value):
        lines.append("%s %s" % (key, value))

    part_sum, small = archive_bytes()
    residual_files = TOTAL_FILES - PORT_FILES - HOLD_FILES - MODEL_FILES
    need(residual_files == 989, "file classes do not partition 80670")
    emit("archive_bytes", part_sum)
    emit("hf_tree_extra_bytes", small)
    emit("hf_tree_files", 10)
    emit("inner_files", TOTAL_FILES)
    emit("port_files", PORT_FILES)
    emit("hold_files", HOLD_FILES)
    emit("model_files", MODEL_FILES)
    emit("other_files", residual_files)
    emit("port_file_ppm", PORT_FILES * 1_000_000 // TOTAL_FILES)
    emit("mean_file_bytes", part_sum // TOTAL_FILES)
    emit("mean_file_remainder", part_sum % TOTAL_FILES)

    # J == 1 is required by weights/functions.py. The tensor axis is
    # len(levels)+1, so the stored base array is (5, 2, 2, cells), not (5, 79, 79, cells).
    weight_axis = 1 + 1
    base_bytes = 5 * weight_axis * weight_axis * CELLS * 8
    low_bytes = (46 + 1) * 5 * CELLS * 8
    emit("weight_base_bytes", base_bytes)
    emit("weight_low_bytes_at_depth_cap_46", low_bytes)
    emit("weight_base_ppm_of_archive", base_bytes * 1_000_000 // part_sum)

    named_fields = 2 + 4 * K_PARAMS
    emit("named_orbit_fields_at_k48", named_fields)
    emit("diamond_modes_L78", (2 * LEVEL + 1) * (2 * LEVEL + 1))
    emit("cells", CELLS)
    emit("blocks", LEVEL + 1)

    # Aligned significands. |m| <= 2^53-1, J <= 2^24.
    j_max = 2 ** 24
    significand = 2 ** 53 - 1
    aligned_abs = j_max * significand * significand
    emit("aligned_abs_max", aligned_abs)
    emit("aligned_two_abs_bits", (2 * aligned_abs).bit_length())
    need(2 * aligned_abs == 2 ** 131 - 2 ** 79 + 2 ** 25, "aligned two-abs identity")
    need(2 * aligned_abs < 2 ** 131, "aligned dot does not fit under 2^131")
    need(2 ** 62 < 2 * aligned_abs, "rns62 unexpectedly holds the aligned dot")
    need(2 ** 84 < 2 * aligned_abs, "rns84 unexpectedly holds the aligned dot")
    emit("rns62_holds_aligned_dot", 0)
    emit("rns84_holds_aligned_dot", 0)
    emit("p_2_131_holds_aligned_dot", 1)

    # Place values of finite binary64: multiples of 2^(-1074), magnitude < 2^1024.
    # A product is a multiple of 2^(-2148). Its Kulisch integer is < 2^4196.
    # J <= 2^24 pushes the sum's magnitude below 2^4220, so a signed window
    # needs P >= 2^4221.
    one_product = significand * significand * 2 ** (971 + 971 + 2148)
    need(one_product == 2 ** 4196 - 2 ** 4144 + 2 ** 4090, "kulisch product identity")
    sum_max = j_max * one_product
    need(sum_max == 2 ** 4220 - 2 ** 4168 + 2 ** 4114, "kulisch sum identity")
    power_gap = 2 ** 4221 - (2 * sum_max + 1)
    need(power_gap == 2 ** 4169 - 2 ** 4115 - 1, "kulisch power gap")
    need(one_product.bit_length() == 4196, "product width")
    need(one_product < 2 ** 4196, "product bound")
    emit("kulisch_one_product_bits", one_product.bit_length())
    emit("kulisch_sum_abs_bits_J_2_24", sum_max.bit_length())
    emit("kulisch_signed_modulus_bits", (2 * sum_max).bit_length())
    emit("kulisch_power_gap_holds", 1)
    place_span = 1942 - (-2148)
    emit("unaligned_place_span", place_span)
    high = significand * significand << (971 + 971 + 2148)
    low = 1
    shift = high.bit_length() - 131
    need((high >> shift) == ((high + low) >> shift), "131-bit window did not drop the low place")
    need(high + low != high, "low place was already zero")
    emit("p_2_131_holds_unaligned_dot", 0)

    modulus_62 = 2 ** 62 - 1
    sample = 2 ** 100 + 17
    folded = balanced(sample, modulus_62)
    need(folded != sample, "62-bit modulus reconstructed a 100-bit integer")
    wide_moduli, wide_product = moduli_for(abs(sample))
    residues = [sample % modulus for modulus in wide_moduli]
    recovered, product = crt(residues, wide_moduli)
    need(product == wide_product, "crt product")
    need(balanced(recovered, product) == sample, "wide crt missed an aligned integer")
    emit("crt_recovers_2_100", 1)

    # Exact rectangular port, stored dense and as two thin factors.
    left, right = build_factors()
    dense = dense_from_factors(left, right)
    vector = [(j % 7) - 3 for j in range(PORT_M)]
    truth = matvec(dense, vector)
    thin = compressed_port_matvec(left, right, vector)
    need(truth == thin, "factor matvec differs from the dense port")
    bound = 0
    umax = max(max_abs(row) for row in left)
    vmax = max(max_abs(row) for row in right)
    xmax = max_abs(vector)
    bound = RANK * umax * (PORT_M * vmax * xmax)
    moduli, product = moduli_for(bound)
    need(product > 2 * bound, "port modulus product")
    recovered_mv = rns_matvec(dense, vector, moduli)
    need(recovered_mv == truth, "RNS port matvec")
    # Same residues from the thin factors: project, then expand, all mod p.
    thin_rns = []
    for modulus in moduli:
        projected = []
        for s in range(RANK):
            total = 0
            for j in range(PORT_M):
                total = (total + right[j][s] * vector[j]) % modulus
            projected.append(total)
        for i in range(MESH_N):
            total = 0
            for s in range(RANK):
                total = (total + left[i][s] * projected[s]) % modulus
            if len(thin_rns) < MESH_N:
                thin_rns.append([total])
            else:
                thin_rns[i].append(total)
    thin_values = []
    for i in range(MESH_N):
        value, _product = crt(thin_rns[i], moduli)
        thin_values.append(balanced(value, product))
    need(thin_values == truth, "RNS thin port matvec")
    dense_entries = MESH_N * PORT_M
    thin_entries = MESH_N * RANK + PORT_M * RANK
    emit("port_dense_entries", dense_entries)
    emit("port_thin_entries", thin_entries)
    emit("port_compression_ppm", dense_entries * 1_000_000 // thin_entries)
    dense_muls = MESH_N * PORT_M * 1
    # Dense matvec is n*m multiplies. Thin matvec is m*r + n*r multiplies.
    thin_muls = PORT_M * RANK + MESH_N * RANK
    emit("port_matvec_mul_dense", dense_muls)
    emit("port_matvec_mul_thin", thin_muls)
    emit("port_mul_speedup_ppm", dense_muls * 1_000_000 // thin_muls)
    emit("port_rns_channels", len(moduli))
    emit("port_rns_matches", 1)

    full, kept, residual, epsilon = build_weight()
    square = gram_diagonal(full, left)
    probe = [(i % 5) - 2 for i in range(MESH_N)]
    true_form = bilinear(square, probe)
    compressed_form = compressed_bilinear(full, left, probe)
    need(true_form == compressed_form, "compressed bilinear form")
    trunc_form = compressed_bilinear(kept, left, probe)
    # The finite-rank term is not truncated. Only the diagonal weight is.
    remainder = true_form - trunc_form
    energy = dot(probe, probe)
    need(trunc_form > 0, "truncated weight lost coercivity on the probe")
    need(abs(remainder) <= epsilon * energy, "Chebyshev residual escaped its enclosure")
    # The bound is the max-norm of the dropped weight. One-hot at the worst node is sharp
    # up to that node's residual, which is at most epsilon.
    worst = max(range(MESH_N), key=lambda j: abs(residual[j]))
    one_hot = [1 if j == worst else 0 for j in range(MESH_N)]
    one_true = compressed_bilinear(full, left, one_hot)
    one_trunc = compressed_bilinear(kept, left, one_hot)
    need(one_true - one_trunc == residual[worst], "one-hot residual identity")
    form_bound = MESH_N * max(full) * 4 + RANK * (MESH_N * umax * 2) ** 2
    form_moduli, form_product = moduli_for(form_bound)
    rns_form = rns_dot(probe, matvec(square, probe), form_moduli)[0]
    need(rns_form == true_form, "RNS bilinear form")
    emit("chebyshev_degree", CHEB_DEGREE)
    emit("chebyshev_kept", CHEB_KEEP)
    emit("weight_epsilon", epsilon)
    emit("bilinear_true", true_form)
    emit("bilinear_trunc", trunc_form)
    emit("bilinear_remainder", remainder)
    emit("bilinear_tail_ppm", abs(remainder) * 1_000_000 // abs(true_form))
    emit("residual_enclosure_holds", 1)
    emit("weight_dense_entries", MESH_N)
    emit("weight_spectral_entries", CHEB_KEEP + 1)
    emit("form_dense_entries", MESH_N * MESH_N)
    emit("form_generator_entries", MESH_N + MESH_N * RANK)
    emit(
        "form_compression_ppm",
        (MESH_N * MESH_N) * 1_000_000 // (MESH_N + MESH_N * RANK),
    )
    emit("rns_bilinear_matches", 1)

    # Dropped-bit enclosure. Fine-grid integers, keep multiples of G.
    fine = [-(2 ** 18) + 11, 2 ** 20 + 5, 7, -(2 ** 16) - 3, 2 ** 22 + 9]
    grain = 2 ** 10
    quotients = [value // grain for value in fine]
    remainders = [value - grain * quot for value, quot in zip(fine, quotients)]
    need(all(abs(rem) < grain for rem in remainders), "toward-zero remainder")
    true_sum = sum(fine)
    center = grain * sum(quotients)
    room = len(fine) * (grain - 1)
    need(abs(true_sum - center) <= room, "dropped-bit enclosure")
    need(center != true_sum, "truncation was accidentally exact")
    qmoduli, qproduct = moduli_for(abs(sum(quotients)))
    qdot = rns_dot(quotients, [1] * len(quotients), qmoduli)[0]
    need(qdot == sum(quotients), "RNS sum of kept digits")
    emit("dropped_center", center)
    emit("dropped_true", true_sum)
    emit("dropped_room", room)
    emit("dropped_enclosure_holds", 1)

    # A short aligned dot, with significands of SIGNIFICAND_BITS, through the
    # certificate's own choose_moduli rule. bits_a + bits_b <= B.
    length = DOT_J
    scale_bits = SIGNIFICAND_BITS
    left_dot = [((i * 17 + 3) % (2 ** scale_bits - 1)) - 2 ** (scale_bits - 2) for i in range(length)]
    right_dot = [((i * 13 + 9) % (2 ** scale_bits - 1)) - 2 ** (scale_bits - 2) for i in range(length)]
    exact_dot = dot(left_dot, right_dot)
    plan_bits = scale_bits + scale_bits
    # choose_moduli(B) demands P >= 2^(B+9) + 2^(B-11), which is far above 2*|dot|.
    _nmod, _nchan, plan_product = plan_channels(plan_bits, False)
    plan_moduli = [modulus for modulus, _kind in choose_moduli(plan_bits, False)]
    rns_value = rns_dot(left_dot, right_dot, plan_moduli)[0]
    need(plan_product > 2 * abs(exact_dot), "certificate plan is narrower than the dot")
    need(rns_value == exact_dot, "certificate moduli missed an aligned dot")
    emit("aligned_demo_dot", exact_dot)
    emit("aligned_demo_matches", 1)
    emit("aligned_demo_moduli", len(plan_moduli))

    real_count, real_channels, _real_product = plan_channels(180, False)
    complex_count, complex_channels, complex_product = plan_channels(180, True)
    complex_plan = choose_moduli(180, True)
    split_used = sum(1 for _modulus, kind in complex_plan if kind == 1)
    inert_used = sum(1 for _modulus, kind in complex_plan if kind == 2)
    naive_channels = 4 * real_channels
    karatsuba_channels = 3 * real_channels
    emit("plan180_real_moduli", real_count)
    emit("plan180_real_channels", real_channels)
    emit("plan180_complex_moduli", complex_count)
    emit("plan180_complex_channels", complex_channels)
    emit("plan180_split_used", split_used)
    emit("plan180_inert_used", inert_used)
    emit("plan180_complex_product_bits", complex_product.bit_length())
    need(split_used == 20 and inert_used == 6 and complex_channels == 58, "180-bit split point")
    emit("plan180_naive_complex_channels", naive_channels)
    emit("plan180_karatsuba_channels", karatsuba_channels)
    emit("plan180_naive_over_split_ppm", naive_channels * 1_000_000 // complex_channels)
    need(len(SPLIT_MODULI) == 22 and len(INERT_MODULI) == 18, "split or inert count")
    emit("split_moduli", len(SPLIT_MODULI))
    emit("inert_moduli", len(INERT_MODULI))

    odd_primes = [p for p in primes_upto(251) if p > 2]
    quat_left = (1, 2, 3, 4)
    quat_right = (5, -6, 7, -8)
    quat_ok = 0
    for prime in odd_primes:
        root = sum_of_two_squares_for_minus_one(prime)
        need(root is not None, "odd prime has no sum of two squares for -1")
        image = quaternion_matrix(quaternion_multiply(quat_left, quat_right), root, prime)
        product_image = matrix_multiply(
            quaternion_matrix(quat_left, root, prime),
            quaternion_matrix(quat_right, root, prime),
            prime,
        )
        if image == product_image:
            quat_ok += 1
    need(quat_ok == len(odd_primes) == 53, "quaternion split count")
    emit("quaternion_odd_primes", quat_ok)
    emit("quaternion_homomorphism_holds", 1)
    # One 2x2 matrix product is 8 real multiplies. Four quaternion coefficients,
    # multiplied naively, are 16 real multiplies. The ratio is exact and algebraic.
    emit("quaternion_macs_naive", 16)
    emit("quaternion_macs_matrix", 8)

    # Stage-13 shift. 2^(-70) < 10^(-21) < 2^(-69).
    need(2 ** 69 < 10 ** 21 < 2 ** 70, "delta binade")
    emit("delta_num_10_21_over_2_80", 2 ** 80 // 10 ** 21)
    # Unit-scale fraction bits B=80 resolve 10^(-21) this many grid steps.
    emit("grid80_steps_per_1e_21", 2 ** 80 // 10 ** 21)
    emit("grid80_remainder", 2 ** 80 % 10 ** 21)

    # Scratch fronts, not the archive. Double-double: 16 bytes real, 32 bytes complex.
    real_n = 152642
    complex_n = 79386
    real_front = real_n * (real_n + 1) // 2 * 16
    complex_front = complex_n * (complex_n + 1) // 2 * 32
    emit("real_front_n", real_n)
    emit("real_front_lower_dd_bytes", real_front)
    emit("complex_front_n", complex_n)
    emit("complex_front_lower_dd_bytes", complex_front)

    # Ozaki at the real front. ceil(log2(n)) = 18 because
    # 2^17 = 131072 < n <= 262144 = 2^18.
    # A pure 17-bit slice product fits in binary64. Pairing two saturated
    # slices first makes an 18-bit factor, and that product does not.
    need(2 ** 17 < real_n <= 2 ** 18, "front log")
    slice_bits = (53 - 18) // 2
    slices = 6
    pure = real_n * ((2 ** slice_bits) - 1) ** 2
    paired_factor = 2 * ((2 ** slice_bits) - 1)
    paired = real_n * paired_factor ** 2
    pair_limit = (2 ** 53 - 1) // (paired_factor ** 2)
    need(slice_bits == 17 and slices * slice_bits == 102, "ozaki arithmetic")
    need(pure.bit_length() == 52 and pure <= 2 ** 53 - 1, "pure slice leaves binary64")
    excess_over_2_53 = paired - 2 ** 53
    excess_over_mantissa = paired - (2 ** 53 - 1)
    need(excess_over_2_53 == 1_482_119_057_068_296, "excess over 2^53")
    need(excess_over_mantissa == 1_482_119_057_068_297, "excess over 2^53-1")
    need(excess_over_mantissa == excess_over_2_53 + 1, "adjacent excesses")
    need(paired == 2 ** 53 + excess_over_2_53, "paired overflow identity")
    need(paired == (2 ** 53 - 1) + excess_over_mantissa, "paired mantissa identity")
    need(real_n > pair_limit, "paired schedule still exact at this n")
    left_slices = [1 if k in (0, 5) else 0 for k in range(slices)]
    right_slices = [3 if k == 0 else 1 if k == 5 else 0 for k in range(slices)]
    base = 2 ** slice_bits
    accumulated = 0
    calls = 0
    for i in range(slices):
        for j in range(slices):
            calls += 1
            accumulated += left_slices[i] * right_slices[j] * (base ** (i + j))
    need(calls == slices * slices, "square schedule")
    need(accumulated == (2 ** 85 + 1) * (2 ** 85 + 3), "slice products miss the integer")
    slices_106 = 7
    need(6 * slice_bits < 106 <= slices_106 * slice_bits, "double-double slice count")
    width_16 = 16
    slices_16 = 7
    pair_16 = real_n * (2 * ((2 ** width_16) - 1)) ** 2
    need(6 * width_16 < 102 <= slices_16 * width_16, "16-bit slice count")
    need(pair_16 <= 2 ** 53 - 1, "16-bit pairing leaves binary64")
    # Concat-fusion. The cross term is
    # concat(L_i, L_j) @ concat(R_j, R_i) = L_i R_j + L_j R_i
    # at inner length 2n. The diagonal L_i R_i stays at inner length n.
    # 2^18 = 262144 < 2n = 305284 <= 524288 = 2^19, so beta stays 17.
    two_n = 2 * real_n
    need(2 ** 18 < two_n <= 2 ** 19, "fused width log")
    fused_bits = (53 - 19) // 2
    concat_bound = two_n * ((2 ** slice_bits) - 1) ** 2
    need(fused_bits == 17 and fused_bits == slice_bits, "fused beta stays 17")
    need(concat_bound == 5_244_659_155_904_644, "concat bound")
    need(concat_bound <= 2 ** 53 - 1, "concat fits binary64")
    concat_slack = (2 ** 53) - concat_bound
    need(concat_slack == 3_762_540_098_836_348, "concat slack")
    gcd_concat, _gx, _gy = egcd(concat_bound, 2 ** 53)
    ratio_num = concat_bound // gcd_concat
    ratio_den = (2 ** 53) // gcd_concat
    need(gcd_concat == 4, "concat ratio gcd")
    need(ratio_num == 1_311_164_788_976_161, "concat ratio numerator")
    need(ratio_den == 2_251_799_813_685_248, "concat ratio denominator")
    need(not (concat_bound > 2 ** 53), "concat guard stays closed")
    # Each limb is in [-(2^17-1), 2^17-1]. A partial sum of at most 2n
    # such products has absolute value at most the concat bound.
    need(((2 ** slice_bits) - 1) ** 2 * two_n == concat_bound, "partial sum bound")
    concat_acc = 0
    concat_launches = 0
    diag_launches = 0
    cross_launches = 0
    inner_units = 0
    for i in range(slices):
        concat_launches += 1
        diag_launches += 1
        inner_units += real_n
        concat_acc += left_slices[i] * right_slices[i] * (base ** (i + i))
        for j in range(i + 1, slices):
            concat_launches += 1
            cross_launches += 1
            inner_units += two_n
            concat_acc += (
                left_slices[i] * right_slices[j] + left_slices[j] * right_slices[i]
            ) * (base ** (i + j))
    need(concat_launches == slices * (slices + 1) // 2, "concat launch count")
    need(concat_launches == 21, "102-bit concat launches")
    need(diag_launches == 6 and cross_launches == 15, "concat split")
    need(inner_units == calls * real_n, "concat volume is 36 width-n products")
    need(concat_acc == accumulated, "concat matches the square slice products")
    concat_launches_106 = slices_106 * (slices_106 + 1) // 2
    need(concat_launches_106 == 28, "106-bit concat launches")
    # (-3 + 5*2^17)(7 - 2^17) through the same two-slice accumulation.
    signed_left = (-3, 5)
    signed_right = (7, -1)
    signed_acc = 0
    signed_calls = 0
    for i in range(2):
        signed_calls += 1
        signed_acc += signed_left[i] * signed_right[i] * (base ** (i + i))
        for j in range(i + 1, 2):
            signed_calls += 1
            signed_acc += (
                signed_left[i] * signed_right[j] + signed_left[j] * signed_right[i]
            ) * (base ** (i + j))
    need(signed_calls == 3, "signed concat launches")
    need(signed_acc == (-3 + 5 * base) * (7 - base), "signed concat matches the product")
    need(signed_acc == -85_894_365_205, "signed concat witness")
    emit("ozaki_slice_bits", slice_bits)
    emit("ozaki_pure_slice_bits", pure.bit_length())
    emit("ozaki_slices_for_102_bits", slices)
    emit("ozaki_dgemm_calls", calls)
    emit("ozaki_paired_dgemm_calls", slices * (slices + 1) // 2)
    # Receipt names stay off the stage-13 stdout key ozaki_paired_overflow.
    # That key there is paired - (2^53 - 1). These two are the adjacent excesses.
    emit("ozaki_paired_excess_over_2_53", excess_over_2_53)
    emit("ozaki_paired_excess_over_2_53_minus_1", excess_over_mantissa)
    emit("ozaki_paired_n_max", pair_limit)
    emit("ozaki_dgemm_calls_106", slices_106 * slices_106)
    emit("ozaki_dgemm_calls_16bit_paired", slices_16 * (slices_16 + 1) // 2)
    emit("ozaki_concat_bound", concat_bound)
    emit("ozaki_concat_slack", concat_slack)
    emit("ozaki_concat_ratio_num", ratio_num)
    emit("ozaki_concat_ratio_den", ratio_den)
    emit("ozaki_concat_beta", fused_bits)
    emit("ozaki_concat_launches", concat_launches)
    emit("ozaki_concat_diag", diag_launches)
    emit("ozaki_concat_cross", cross_launches)
    emit("ozaki_concat_width_k", calls)
    emit("ozaki_concat_launches_106", concat_launches_106)
    emit("ozaki_concat_signed", signed_acc)

    k_block = 131056
    caller_k = 130944
    tile = 128 * 128
    signed_corner = 2 ** 14
    interior = 127 * 127
    emit("int8_interior_k_block", interior * k_block)
    emit("int8_signed_corner_caller", signed_corner * caller_k)
    emit("int8_signed_corner_k_block", signed_corner * k_block)
    need(signed_corner * caller_k == 2_145_386_496, "caller int8 partial")
    need(signed_corner * k_block <= 2 ** 31 - 1, "k_block signed corner")
    need(tile * 131071 <= 2 ** 31 - 1 < tile * 131072, "int32 tile guard")
    emit("k_block_max", k_block)

    # Equal-file extrapolation is reported as such and is not a measurement.
    emit("equal_file_port_bytes", PORT_FILES * (part_sum // TOTAL_FILES))
    emit("byte_split_measured", 0)

    emit("checks", "pass")
    sys.stdout.write("\n".join(lines) + "\n")
    sys.stdout.write("ALL_RNS_CERT_CHECKS_PASS\n")


if __name__ == "__main__":
    main()
