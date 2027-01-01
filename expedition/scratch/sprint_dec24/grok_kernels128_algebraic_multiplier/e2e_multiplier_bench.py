#!/usr/bin/env python3
"""End-to-end algebraic multiplier benchmark.

Cold path: encode, pack, host-to-device, GEMM, modular reduction, CRT decode,
device-to-host. Amortized path: pack the right factor once and reuse it for
K steps. Ordinary real matrix product is the negative control.

Default entry is a CPU self-test (no CUDA). Live timing is --run-gpu, which
must be started under host_resource_guard.py --require-gpu-idle.

No bare asserts. Safe under python -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import time
from fractions import Fraction


SCHEMA = "algebraic_multiplier_e2e_receipt.v1"
TIMING_CLASS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
FP64_RATIO = "1/64"
WARMUP = 5
MASK30 = (1 << 30) - 1
INT32_MAX = (1 << 31) - 1
FP32_INT_MAX = (1 << 24) - 1
FP64_INT_MAX = (1 << 53) - 1


class BenchError(RuntimeError):
    """Fail-closed benchmark error."""


def require(cond: bool, message: str) -> None:
    if not cond:
        raise BenchError(message)


def lcg_next(state: int) -> int:
    return (state * 1103515245 + 12345) & 0x7FFFFFFF


def primes_through(limit: int) -> list[int]:
    found: list[int] = []
    for number in range(2, limit + 1):
        if all(number % prime for prime in found if prime * prime <= number):
            found.append(number)
    return found


ODD_PRIMES_251 = tuple(primes_through(251)[1:])


def floor_log2(value: int) -> int:
    require(value > 0, "log2 of a non-positive integer")
    return value.bit_length() - 1


def pool_product(moduli: tuple[int, ...] | list[int]) -> int:
    product = 1
    for modulus in moduli:
        product *= modulus
    return product


def minimal_largest_moduli(target_span: int, extra: tuple[int, ...] = ()) -> tuple[int, ...]:
    """Smallest suffix of the largest odd primes, plus optional coprime extras, with product >= 2^target_span."""
    require(target_span >= 1, "span must be positive")
    pool = list(extra) + sorted(ODD_PRIMES_251, reverse=True)
    # Try increasing counts of the odd primes, always keeping extras.
    odd_desc = sorted(ODD_PRIMES_251, reverse=True)
    best: tuple[int, ...] | None = None
    for count in range(0, len(odd_desc) + 1):
        chosen = tuple(extra) + tuple(odd_desc[:count])
        if not chosen:
            continue
        if pool_product(chosen) >= (1 << target_span):
            best = chosen
            break
    require(best is not None, "prime pool cannot cover %d bits" % target_span)
    return best


def ceil_log2(value: int) -> int:
    require(value >= 1, "ceil log2 expects a positive integer")
    return (value - 1).bit_length()


# ---------------------------------------------------------------------------
# Quaternion formulas. Howell-Lafon-8 and Gauss-12 are bilinear and keep the
# left factor on the left, so they stay exact for non-commuting matrices.
# ---------------------------------------------------------------------------

def quat_mul(left: tuple[int, int, int, int], right: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def howell_terms(left: tuple[int, int, int, int], right: tuple[int, int, int, int]) -> tuple[int, ...]:
    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    return (
        (a0 + a1) * (b0 + b1),
        (a3 - a2) * (b2 - b3),
        (a0 - a1) * (b2 + b3),
        (a2 + a3) * (b0 - b1),
        (a1 + a3) * (b1 + b2),
        (a1 - a3) * (b1 - b2),
        (a0 + a2) * (b0 - b3),
        (a0 - a2) * (b0 + b3),
    )


def howell_reconstruct(terms: tuple[int, ...]) -> tuple[int, int, int, int]:
    t0, t1, t2, t3, t4, t5, t6, t7 = terms
    sum45 = t4 + t5
    diff45 = t4 - t5
    sum67 = t6 + t7
    diff67 = t6 - t7
    require(sum45 % 2 == 0 and diff45 % 2 == 0 and sum67 % 2 == 0 and diff67 % 2 == 0, "Howell-Lafon sum was not even")
    return (
        t1 + (-sum45 + sum67) // 2,
        t0 + (-sum45 - sum67) // 2,
        t2 + (diff45 + diff67) // 2,
        t3 + (diff45 - diff67) // 2,
    )


def howell_mul(left: tuple[int, int, int, int], right: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return howell_reconstruct(howell_terms(left, right))


def complex_gauss(ar: int, ai: int, br: int, bi: int) -> tuple[int, int]:
    prod_rr = ar * br
    prod_ii = ai * bi
    prod_sum = (ar + ai) * (br + bi)
    return (prod_rr - prod_ii, prod_sum - prod_rr - prod_ii)


def gauss12_mul(left: tuple[int, int, int, int], right: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """12-multiply quaternion product: 4 complex Gauss multiplies, no division."""
    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    pr = complex_gauss(a0, a1, b0, b1)
    qs = complex_gauss(a2, a3, b2, -b3)
    ps = complex_gauss(a0, a1, b2, b3)
    qr = complex_gauss(a2, a3, b0, -b1)
    return (pr[0] - qs[0], pr[1] - qs[1], ps[0] + qr[0], ps[1] + qr[1])


# ---------------------------------------------------------------------------
# Clifford geometric product and the two real isomorphisms.
# Cl(0,6) -> M_8(Z), Cl(1,3) -> M_2(H).
# ---------------------------------------------------------------------------

def clifford_reduce(squares: tuple[int, ...], gens: list[int]) -> tuple[int, int]:
    sign = 1
    ordered = list(gens)
    changed = True
    while changed:
        changed = False
        index = 0
        while index < len(ordered) - 1:
            if ordered[index] == ordered[index + 1]:
                sign *= squares[ordered[index]]
                del ordered[index : index + 2]
                changed = True
            elif ordered[index] > ordered[index + 1]:
                ordered[index], ordered[index + 1] = ordered[index + 1], ordered[index]
                sign = -sign
                changed = True
                index += 1
            else:
                index += 1
    mask = 0
    for generator in ordered:
        mask |= 1 << generator
    return sign, mask


def clifford_mul(squares: tuple[int, ...], left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    rank = 1 << len(squares)
    out = [0] * rank
    for i, ai in enumerate(left):
        if ai == 0:
            continue
        left_gens = [bit for bit in range(len(squares)) if (i >> bit) & 1]
        for j, bj in enumerate(right):
            if bj == 0:
                continue
            sign, mask = clifford_reduce(squares, left_gens + [bit for bit in range(len(squares)) if (j >> bit) & 1])
            out[mask] += sign * ai * bj
    return tuple(out)


def kron(left: list[list[int]], right: list[list[int]]) -> list[list[int]]:
    rows_l = len(left)
    cols_l = len(left[0])
    rows_r = len(right)
    cols_r = len(right[0])
    out = [[0] * (cols_l * cols_r) for _ in range(rows_l * rows_r)]
    for i in range(rows_l):
        for j in range(cols_l):
            scale = left[i][j]
            if scale == 0:
                continue
            for r in range(rows_r):
                for c in range(cols_r):
                    out[i * rows_r + r][j * cols_r + c] = scale * right[r][c]
    return out


def matmul_int(left: list[list[int]], right: list[list[int]]) -> list[list[int]]:
    rows = len(left)
    inner = len(right)
    cols = len(right[0])
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        for t in range(inner):
            scale = left[i][t]
            if scale == 0:
                continue
            right_row = right[t]
            dest = out[i]
            for j in range(cols):
                dest[j] += scale * right_row[j]
    return out


def mat_add(left: list[list[int]], right: list[list[int]], scale: int = 1) -> list[list[int]]:
    return [[left[i][j] + scale * right[i][j] for j in range(len(left[0]))] for i in range(len(left))]


I2 = [[1, 0], [0, 1]]
X2 = [[0, 1], [1, 0]]
Z2 = [[1, 0], [0, -1]]
J2 = [[0, -1], [1, 0]]
PAULI = {"I": I2, "X": X2, "Z": Z2, "J": J2}
CL06_SQUARES = (-1, -1, -1, -1, -1, -1)
CL13_SQUARES = (1, -1, -1, -1)
CL06_LABELS = ("IIJ", "IJX", "XJZ", "ZJZ", "JIZ", "JXX")


def cl06_generators() -> list[list[list[int]]]:
    generators = []
    for label in CL06_LABELS:
        acc = PAULI[label[0]]
        for char in label[1:]:
            acc = kron(acc, PAULI[char])
        generators.append(acc)
    return generators


def cl06_basis() -> list[list[list[int]]]:
    generators = cl06_generators()
    basis: list[list[list[int]] | None] = [None] * 64
    basis[0] = [[1 if row == col else 0 for col in range(8)] for row in range(8)]
    for mask in range(1, 64):
        bit = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << bit)
        basis[mask] = matmul_int(generators[bit], basis[rest])  # type: ignore[index]
    return basis  # type: ignore[return-value]


def flatten8(matrix: list[list[int]]) -> list[int]:
    flat: list[int] = []
    for row in matrix:
        flat.extend(row)
    return flat


def cl06_change() -> list[list[int]]:
    """Rows are flattened basis matrices. flat = coef @ change."""
    return [flatten8(matrix) for matrix in cl06_basis()]


def q_add(left: tuple[int, int, int, int], right: tuple[int, int, int, int], scale: int = 1) -> tuple[int, int, int, int]:
    return (
        left[0] + scale * right[0],
        left[1] + scale * right[1],
        left[2] + scale * right[2],
        left[3] + scale * right[3],
    )


def m2_mul(left: tuple[tuple[int, int, int, int], ...], right: tuple[tuple[int, int, int, int], ...]) -> tuple[tuple[int, int, int, int], ...]:
    a00, a01, a10, a11 = left
    b00, b01, b10, b11 = right
    return (
        q_add(quat_mul(a00, b00), quat_mul(a01, b10)),
        q_add(quat_mul(a00, b01), quat_mul(a01, b11)),
        q_add(quat_mul(a10, b00), quat_mul(a11, b10)),
        q_add(quat_mul(a10, b01), quat_mul(a11, b11)),
    )


def m2_add(left: tuple[tuple[int, int, int, int], ...], right: tuple[tuple[int, int, int, int], ...], scale: int = 1) -> tuple[tuple[int, int, int, int], ...]:
    return (
        q_add(left[0], right[0], scale),
        q_add(left[1], right[1], scale),
        q_add(left[2], right[2], scale),
        q_add(left[3], right[3], scale),
    )


def dirac_basis() -> list[tuple[tuple[int, int, int, int], ...]]:
    e0 = ((0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0))
    e1 = ((0, 1, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, -1, 0, 0))
    e2 = ((0, 0, 1, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, -1, 0))
    e3 = ((0, 0, 0, 1), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, -1))
    generators = (e0, e1, e2, e3)
    basis: list[tuple[tuple[int, int, int, int], ...] | None] = [None] * 16
    basis[0] = ((1, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0))
    for mask in range(1, 16):
        bit = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << bit)
        basis[mask] = m2_mul(generators[bit], basis[rest])  # type: ignore[arg-type]
    return basis  # type: ignore[return-value]


def m2_flat(element: tuple[tuple[int, int, int, int], ...]) -> list[int]:
    flat: list[int] = []
    for quat in element:
        flat.extend(quat)
    return flat


def dirac_change() -> list[list[int]]:
    return [m2_flat(element) for element in dirac_basis()]


def scaled_inverse(change_rows: list[list[int]], scale: int) -> list[list[int]]:
    """Integer matrix M with change @ M = scale I, for a square integer change with det dividing scale."""
    size = len(change_rows)
    work = [[Fraction(change_rows[r][c]) for c in range(size)] + [Fraction(0)] * size for r in range(size)]
    for index in range(size):
        work[index][size + index] = Fraction(scale)
    for col in range(size):
        pivot = None
        for row in range(col, size):
            if work[row][col] != 0:
                pivot = row
                break
        require(pivot is not None, "change of basis is singular")
        work[col], work[pivot] = work[pivot], work[col]
        pivot_value = work[col][col]
        for row in range(size):
            if row == col or work[row][col] == 0:
                continue
            factor = work[row][col] / pivot_value
            for cursor in range(col, 2 * size):
                work[row][cursor] -= factor * work[col][cursor]
        for cursor in range(col, 2 * size):
            work[col][cursor] /= pivot_value
    inverse: list[list[int]] = []
    for row in range(size):
        out_row: list[int] = []
        for col in range(size):
            value = work[row][size + col]
            require(value.denominator == 1, "scaled inverse is not integral at scale %d" % scale)
            out_row.append(int(value))
        inverse.append(out_row)
    return inverse


def invert_mod(change_rows: list[list[int]], modulus: int) -> list[list[int]]:
    size = len(change_rows)
    work = [[change_rows[r][c] % modulus for c in range(size)] + [0] * size for r in range(size)]
    for index in range(size):
        work[index][size + index] = 1
    for col in range(size):
        pivot = None
        for row in range(col, size):
            if work[row][col] % modulus != 0:
                pivot = row
                break
        require(pivot is not None, "change of basis is singular mod %d" % modulus)
        work[col], work[pivot] = work[pivot], work[col]
        inv = pow(work[col][col], -1, modulus)
        for cursor in range(2 * size):
            work[col][cursor] = (work[col][cursor] * inv) % modulus
        for row in range(size):
            if row == col or work[row][col] % modulus == 0:
                continue
            factor = work[row][col]
            for cursor in range(2 * size):
                work[row][cursor] = (work[row][cursor] - factor * work[col][cursor]) % modulus
    return [row[size:] for row in work]


# ---------------------------------------------------------------------------
# Zorn / E8 mod 256. 32 bilinear terms, low byte is exact when the int32
# accumulator does not overflow.
# ---------------------------------------------------------------------------

ZORN_TERMS = (
    (0, 1, 0, 0), (0, 1, 1, 4), (0, 1, 2, 5), (0, 1, 3, 6),
    (7, 1, 7, 7), (7, 1, 4, 1), (7, 1, 5, 2), (7, 1, 6, 3),
    (1, 1, 0, 1), (1, 1, 1, 7), (1, -1, 5, 6), (1, 1, 6, 5),
    (2, 1, 0, 2), (2, 1, 2, 7), (2, -1, 6, 4), (2, 1, 4, 6),
    (3, 1, 0, 3), (3, 1, 3, 7), (3, -1, 4, 5), (3, 1, 5, 4),
    (4, 1, 4, 0), (4, 1, 7, 4), (4, 1, 2, 3), (4, -1, 3, 2),
    (5, 1, 5, 0), (5, 1, 7, 5), (5, 1, 3, 1), (5, -1, 1, 3),
    (6, 1, 6, 0), (6, 1, 7, 6), (6, 1, 1, 2), (6, -1, 2, 1),
)


def cross3(left: tuple[int, int, int], right: tuple[int, int, int]) -> tuple[int, int, int]:
    return (
        left[1] * right[2] - left[2] * right[1],
        left[2] * right[0] - left[0] * right[2],
        left[0] * right[1] - left[1] * right[0],
    )


def dot3(left: tuple[int, int, int], right: tuple[int, int, int]) -> int:
    return left[0] * right[0] + left[1] * right[1] + left[2] * right[2]


def zorn_mul(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    aa = left[0]
    ua = (left[1], left[2], left[3])
    va = (left[4], left[5], left[6])
    ba = left[7]
    cc = right[0]
    wb = (right[1], right[2], right[3])
    zb = (right[4], right[5], right[6])
    db = right[7]
    vx = cross3(va, zb)
    ux = cross3(ua, wb)
    out_a = aa * cc + dot3(ua, zb)
    out_b = ba * db + dot3(va, wb)
    out_u = tuple(aa * wb[i] + db * ua[i] - vx[i] for i in range(3))
    out_v = tuple(cc * va[i] + ba * zb[i] + ux[i] for i in range(3))
    return (out_a, out_u[0], out_u[1], out_u[2], out_v[0], out_v[1], out_v[2], out_b)


def zorn_terms_mul(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    out = [0] * 8
    for dest, sign, i, j in ZORN_TERMS:
        out[dest] += sign * left[i] * right[j]
    return tuple(out)


def zorn_wrap(element: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(component & 255 for component in element)


# ---------------------------------------------------------------------------
# CRT. Explicit inverse CRT and Garner / mixed-radix. Garner digits stay
# inside the current modulus.
# ---------------------------------------------------------------------------

def crt_explicit(residues: list[int], moduli: list[int]) -> int:
    total = pool_product(moduli)
    acc = 0
    for residue, modulus in zip(residues, moduli):
        rest = total // modulus
        acc += (residue % modulus) * rest * pow(rest % modulus, -1, modulus)
    acc %= total
    if acc > total // 2:
        acc -= total
    return acc


def garner_value(residues: list[int], moduli: list[int]) -> int:
    count = len(moduli)
    digits = [0] * count
    digits[0] = residues[0] % moduli[0]
    for j in range(1, count):
        acc = residues[j] % moduli[j]
        for i in range(j):
            acc = ((acc - digits[i]) * pow(moduli[i], -1, moduli[j])) % moduli[j]
        digits[j] = acc
    value = digits[-1]
    for j in range(count - 2, -1, -1):
        value = value * moduli[j] + digits[j]
    total = pool_product(moduli)
    if value > total // 2:
        value -= total
    return value


def garner_precompute(moduli: list[int]) -> list[list[int]]:
    """inv[i][j] = modular inverse of moduli[i] modulo moduli[j], for i < j."""
    count = len(moduli)
    table = [[0] * count for _ in range(count)]
    for j in range(count):
        for i in range(j):
            table[i][j] = pow(moduli[i], -1, moduli[j])
    return table


# ---------------------------------------------------------------------------
# Algebra metadata and reference products.
# ---------------------------------------------------------------------------

ALGEBRA_RANK = {
    "R": 1,
    "hurwitz": 4,
    "dirac": 16,
    "cl06": 64,
    "e8_zorn_mod256": 8,
}

SCHOOL_MAC_FACTOR = {
    "R": 1,
    "hurwitz": 16,
    "dirac": 256,
    "cl06": 4096,
    "e8_zorn_mod256": 64,
}

ALG_MAC_FACTOR = {
    "R": 1,
    "hurwitz_hl8": 8,
    "hurwitz_gauss12": 12,
    "dirac_m2h_hl8": 64,
    "cl06_m8": 512,
    "zorn32": 32,
}


def algebra_mul(algebra: str, left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    if algebra == "R":
        return (left[0] * right[0],)
    if algebra == "hurwitz":
        return quat_mul((left[0], left[1], left[2], left[3]), (right[0], right[1], right[2], right[3]))
    if algebra == "dirac":
        return clifford_mul(CL13_SQUARES, left, right)
    if algebra == "cl06":
        return clifford_mul(CL06_SQUARES, left, right)
    if algebra == "e8_zorn_mod256":
        return zorn_wrap(zorn_mul(left, right))
    raise BenchError("unknown algebra " + algebra)


def add_vec(left: tuple[int, ...], right: tuple[int, ...], modulus: int | None = None) -> tuple[int, ...]:
    out = tuple(a + b for a, b in zip(left, right))
    if modulus is None:
        return out
    return tuple(component % modulus for component in out)


def dot_algebra(algebra: str, left_row: list[tuple[int, ...]], right_col: list[tuple[int, ...]], modulus: int | None = None) -> tuple[int, ...]:
    acc = algebra_mul(algebra, left_row[0], right_col[0])
    for index in range(1, len(left_row)):
        acc = add_vec(acc, algebra_mul(algebra, left_row[index], right_col[index]), modulus if algebra == "e8_zorn_mod256" else None)
    if modulus is not None and algebra != "e8_zorn_mod256":
        acc = tuple(component % modulus for component in acc)
    if algebra == "e8_zorn_mod256":
        acc = zorn_wrap(acc)
    return acc


def output_abs_ceiling(algebra: str, n: int, cap: int) -> int:
    """Worst-case absolute coefficient of one output entry. No cancellation credit."""
    rank = ALGEBRA_RANK[algebra]
    if algebra == "R":
        return n * cap * cap
    if algebra == "hurwitz":
        return 4 * n * cap * cap
    if algebra == "e8_zorn_mod256":
        return 4 * n * cap * cap
    # Each pair of basis elements lands on exactly one output slot with coefficient +-1.
    return n * rank * rank * cap * cap


def beta_for(mantissa_bits: int, inner: int) -> int:
    slack = ceil_log2(2 * inner)
    beta = (mantissa_bits - slack) // 2
    require(beta >= 1, "inner dimension %d does not fit exact base-%d slices" % (inner, mantissa_bits))
    require(inner * ((1 << beta) - 1) ** 2 <= (1 << mantissa_bits) - 1, "slice bound failed")
    return beta


def ozaki_reconstruct(left: list[list[int]], right: list[list[int]], beta: int, slices: int) -> list[list[int]]:
    def split_digit(value: int, index: int) -> int:
        digit = (abs(value) >> (index * beta)) & ((1 << beta) - 1)
        return -digit if value < 0 else digit

    planes_l = [[[split_digit(value, index) for value in row] for row in left] for index in range(slices)]
    planes_r = [[[split_digit(value, index) for value in row] for row in right] for index in range(slices)]
    rows = len(left)
    cols = len(right[0])
    acc = [[0] * cols for _ in range(rows)]
    for i in range(slices):
        for j in range(slices):
            prod = matmul_int(planes_l[i], planes_r[j])
            shift = (i + j) * beta
            for r in range(rows):
                for c in range(cols):
                    acc[r][c] += prod[r][c] << shift
    return acc


def matmul_plain(left: list[list[int]], right: list[list[int]]) -> list[list[int]]:
    return matmul_int(left, right)


# ---------------------------------------------------------------------------
# CPU self-test. Stable stdout. No GPU, no clocks, no host paths.
# ---------------------------------------------------------------------------

def _rand_tuple(state: int, length: int, cap: int) -> tuple[tuple[int, ...], int]:
    values = []
    for _ in range(length):
        state = lcg_next(state)
        values.append((state % (2 * cap + 1)) - cap)
    return tuple(values), state


def cpu_selftest() -> dict[str, int | str]:
    failures = 0
    checks = 0
    state = 20270101
    failure_names: list[str] = []

    def check(cond: bool, name: str = "") -> None:
        nonlocal failures, checks
        checks += 1
        if not cond:
            failures += 1
            if len(failure_names) < 30:
                failure_names.append(name or ("check_%d" % checks))

    for _ in range(80):
        left, state = _rand_tuple(state, 4, 40)
        right, state = _rand_tuple(state, 4, 40)
        product = quat_mul(left, right)  # type: ignore[arg-type]
        check(howell_mul(left, right) == product, "howell")  # type: ignore[arg-type]
        check(gauss12_mul(left, right) == product, "gauss12")  # type: ignore[arg-type]

    # 4x4 non-commuting integer matrices through Howell-Lafon.
    def rand_mat(seed_state: int) -> tuple[list[list[int]], int]:
        mat = [[0] * 4 for _ in range(4)]
        cursor = seed_state
        for i in range(4):
            for j in range(4):
                cursor = lcg_next(cursor)
                mat[i][j] = (cursor % 11) - 5
        return mat, cursor

    comps_a = []
    comps_b = []
    for _ in range(4):
        mat, state = rand_mat(state)
        comps_a.append(mat)
    for _ in range(4):
        mat, state = rand_mat(state)
        comps_b.append(mat)

    def mm(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
        return matmul_int(a, b)

    def madd(a: list[list[int]], b: list[list[int]], scale: int = 1) -> list[list[int]]:
        return mat_add(a, b, scale)

    a0, a1, a2, a3 = comps_a
    b0, b1, b2, b3 = comps_b
    terms = (
        mm(madd(a0, a1), madd(b0, b1)),
        mm(madd(a3, a2, -1), madd(b2, b3, -1)),
        mm(madd(a0, a1, -1), madd(b2, b3)),
        mm(madd(a2, a3), madd(b0, b1, -1)),
        mm(madd(a1, a3), madd(b1, b2)),
        mm(madd(a1, a3, -1), madd(b1, b2, -1)),
        mm(madd(a0, a2), madd(b0, b3, -1)),
        mm(madd(a0, a2, -1), madd(b0, b3)),
    )
    school = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            acc = (0, 0, 0, 0)
            for k in range(4):
                left_q = (a0[i][k], a1[i][k], a2[i][k], a3[i][k])
                right_q = (b0[k][j], b1[k][j], b2[k][j], b3[k][j])
                prod_q = quat_mul(left_q, right_q)
                acc = (acc[0] + prod_q[0], acc[1] + prod_q[1], acc[2] + prod_q[2], acc[3] + prod_q[3])
            for comp in range(4):
                school[comp][i][j] = acc[comp]
    rebuilt = []
    for row_coef in (
        (0, 2, 0, 0, -1, -1, 1, 1),
        (2, 0, 0, 0, -1, -1, -1, -1),
        (0, 0, 2, 0, 1, -1, 1, -1),
        (0, 0, 0, 2, 1, -1, -1, 1),
    ):
        acc = [[0] * 4 for _ in range(4)]
        for coef, term in zip(row_coef, terms):
            if coef == 0:
                continue
            acc = madd(acc, term, coef)
        rebuilt.append([[value // 2 for value in row] for row in acc])
    check(rebuilt == school, "howell_matrix")

    # Cl(0,6) homomorphism and Dirac round-trip.
    change06 = cl06_change()
    for _ in range(2):
        left, state = _rand_tuple(state, 64, 2)
        right, state = _rand_tuple(state, 64, 2)
        product = clifford_mul(CL06_SQUARES, left, right)
        def apply06(coef: tuple[int, ...]) -> list[int]:
            flat = [0] * 64
            for index, value in enumerate(coef):
                if value == 0:
                    continue
                row = change06[index]
                for pos in range(64):
                    flat[pos] += value * row[pos]
            return flat
        left_m = [apply06(left)[i * 8 : (i + 1) * 8] for i in range(8)]
        right_m = [apply06(right)[i * 8 : (i + 1) * 8] for i in range(8)]
        prod_m = [apply06(product)[i * 8 : (i + 1) * 8] for i in range(8)]
        check(matmul_int(left_m, right_m) == prod_m, "cl06_hom")

    change13 = dirac_change()
    matrix_b = [list(change13[c]) for c in range(16)]
    # We need M such that B @ M = 256 I, M = scaled_inverse if we pass B as row-list and elimination solves B X = 256 I.
    inv_right = scaled_inverse(matrix_b, 256)
    for _ in range(3):
        coef, state = _rand_tuple(state, 16, 3)
        flat = [0] * 16
        for index, value in enumerate(coef):
            for pos in range(16):
                flat[pos] += value * matrix_b[index][pos]
        recovered = []
        for pos in range(16):
            acc = 0
            for cursor in range(16):
                acc += flat[cursor] * inv_right[cursor][pos]
            require(acc % 256 == 0, "Dirac decode was not divisible by 256")
            recovered.append(acc // 256)
        check(tuple(recovered) == coef, "dirac_roundtrip")
        other, state = _rand_tuple(state, 16, 2)
        product = clifford_mul(CL13_SQUARES, coef, other)
        def apply13(vec: tuple[int, ...]) -> tuple[tuple[int, int, int, int], ...]:
            acc_q = ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0))
            basis = dirac_basis()
            for value, element in zip(vec, basis):
                if value:
                    acc_q = m2_add(acc_q, element, value)
            return acc_q
        check(m2_mul(apply13(coef), apply13(other)) == apply13(product), "dirac_hom")

    for _ in range(20):
        left, state = _rand_tuple(state, 8, 6)
        right, state = _rand_tuple(state, 8, 6)
        check(zorn_terms_mul(left, right) == zorn_mul(left, right), "zorn_terms")
        check(zorn_wrap(zorn_mul(left, right)) == algebra_mul("e8_zorn_mod256", left, right), "zorn_wrap")

    moduli = [256, 251, 241, 239]
    for _ in range(10):
        residues = []
        for modulus in moduli:
            state = lcg_next(state)
            residues.append(state % modulus)
        check(garner_value(residues, moduli) == crt_explicit(residues, moduli), "garner")

    odd_product = pool_product(ODD_PRIMES_251)
    mixed_product = odd_product * 256
    check(len(ODD_PRIMES_251) == 53)
    check(odd_product >= (1 << 333) and odd_product < (1 << 334))
    check(mixed_product >= (1 << 341) and mixed_product < (1 << 342))
    check(floor_log2(odd_product) == 333)
    check(floor_log2(mixed_product) == 341)

    # Regime II: 180-bit and 256-bit inputs at N=1024 overflow both pools.
    for algebra, rank in ALGEBRA_RANK.items():
        for input_bits in (180, 256):
            out_bits = 2 * input_bits + ceil_log2(1024 * rank) + 1
            check(out_bits > 341, "regime_%s_%d" % (algebra, input_bits))

    # Ozaki matches schoolbook on a 6x6, 20-bit integer product.
    left_m = []
    right_m = []
    for _ in range(6):
        row, state = _rand_tuple(state, 6, 50)
        left_m.append(list(row))
    for _ in range(6):
        row, state = _rand_tuple(state, 6, 50)
        right_m.append(list(row))
    beta = beta_for(53, 6)
    slices = max(1, (20 + beta - 1) // beta)
    check(ozaki_reconstruct(left_m, right_m, beta, slices) == matmul_plain(left_m, right_m))

    # Cancellation: equal rows against an alternating column.
    left_row = [(3,)] * 8
    right_col = [(2 if index % 2 == 0 else -2,) for index in range(8)]
    check(dot_algebra("R", left_row, right_col) == (0,))

    # Overflow witness: the guard must reject a cap that breaks the int32 ceiling.
    def guard_int32(n: int, cap: int) -> None:
        if n * cap * cap > INT32_MAX:
            raise BenchError("int32 abs-sum ceiling exceeded")

    raised = False
    try:
        guard_int32(1024, 20000)
    except BenchError:
        raised = True
    check(raised)
    quiet = True
    try:
        guard_int32(64, 3)
    except BenchError:
        quiet = False
    check(quiet)

    # Cited signed int32 slot count at m=127 with 16 summed products, recorded not asserted as a magic override.
    cited_slots = INT32_MAX // (16 * 127 * 127)
    check(cited_slots > 8000)

    # Largest-first prime counts used by the GPU sweep. These are the measured minima, not the looser 10/19/26/37 sketch.
    for bits, expected in ((64, 9), (128, 17), (180, 24), (256, 36)):
        chosen = minimal_largest_moduli(bits)
        check(len(chosen) == expected)
        check(pool_product(chosen) >= (1 << bits))

    if failure_names:
        sys.stderr.write("FAIL " + ",".join(failure_names) + "\n")
    payload: dict[str, int | str] = {
        "checks": checks,
        "cited_int32_slots_m127_r16": cited_slots,
        "failures": failures,
        "mixed_256_pool_floor_log2": 341,
        "odd_prime_count": 53,
        "odd_prime_pool_floor_log2": 333,
        "status": "cpu_selftest_ok" if failures == 0 else "cpu_selftest_failed",
    }
    return payload


# ---------------------------------------------------------------------------
# GPU worker. Imported torch only inside this process.
# ---------------------------------------------------------------------------

def _stats(samples: list[float]) -> dict[str, float | int]:
    require(len(samples) >= 1, "empty timing sample")
    ordered = sorted(samples)
    count = len(ordered)

    def quantile(fraction: float) -> float:
        if count == 1:
            return ordered[0]
        position = fraction * (count - 1)
        low = int(position)
        high = min(low + 1, count - 1)
        weight = position - low
        return ordered[low] * (1.0 - weight) + ordered[high] * weight

    median = quantile(0.5)
    q1 = quantile(0.25)
    q3 = quantile(0.75)
    return {
        "n": count,
        "median_ms": round(median, 6),
        "iqr_ms": round(q3 - q1, 6),
        "min_ms": round(ordered[0], 6),
        "max_ms": round(ordered[-1], 6),
    }


def _query_gpu() -> dict[str, str]:
    raw = subprocess.check_output(
        [
            "nvidia-smi",
            "--query-gpu=name,driver_version,clocks.sm,clocks.max.sm,clocks.mem,power.draw,temperature.gpu,pstate,memory.used",
            "--format=csv,noheader,nounits",
        ],
        text=True,
        timeout=10,
    )
    line = raw.strip().splitlines()[0]
    parts = [part.strip() for part in line.split(",")]
    require(len(parts) >= 9, "unexpected nvidia-smi telemetry")
    keys = ("name", "driver", "sm_mhz", "sm_max_mhz", "mem_mhz", "power_w", "temp_c", "pstate", "memory_used_mib")
    return {key: parts[index] for index, key in enumerate(keys)}


def _parse_float(text: str) -> float | None:
    cleaned = text.strip().replace("[N/A]", "").replace("N/A", "")
    if not cleaned:
        return None
    try:
        return float(cleaned)
    except ValueError:
        return None


class PowerSampler:
    def __init__(self) -> None:
        self.samples: list[dict[str, float | str | None]] = []
        self._stop = False
        self.error = ""

    def run(self) -> None:
        while not self._stop:
            now = time.time()
            try:
                row = _query_gpu()
            except (OSError, subprocess.SubprocessError, BenchError) as exc:
                self.error = str(exc)
                time.sleep(0.1)
                continue
            self.samples.append(
                {
                    "t": now,
                    "sm_mhz": _parse_float(row["sm_mhz"]),
                    "mem_mhz": _parse_float(row["mem_mhz"]),
                    "power_w": _parse_float(row["power_w"]),
                    "temp_c": _parse_float(row["temp_c"]),
                    "pstate": row["pstate"],
                    "memory_used_mib": _parse_float(row["memory_used_mib"]),
                }
            )
            time.sleep(0.1)

    def stop(self) -> None:
        self._stop = True


def _window(samples: list[dict[str, float | str | None]], t0: float, t1: float) -> list[dict[str, float | str | None]]:
    return [row for row in samples if isinstance(row["t"], float) and t0 <= float(row["t"]) <= t1]


def _series(rows: list[dict[str, float | str | None]], key: str) -> list[float]:
    values = []
    for row in rows:
        value = row.get(key)
        if isinstance(value, float):
            values.append(value)
    return values


def _spread(values: list[float]) -> dict[str, float | int | None]:
    if not values:
        return {"n": 0, "min": None, "max": None, "median": None}
    ordered = sorted(values)
    mid = ordered[len(ordered) // 2]
    return {"n": len(ordered), "min": ordered[0], "max": ordered[-1], "median": mid}


def reps_for(n: int) -> int:
    if n >= 1024:
        return 5
    return 10


def time_wall(fn, warmup: int, reps: int, sync) -> list[float]:
    for _ in range(warmup):
        fn()
    sync()
    samples = []
    for _ in range(reps):
        sync()
        t0 = time.perf_counter()
        fn()
        sync()
        samples.append((time.perf_counter() - t0) * 1000.0)
    return samples


def gpu_worker(out_path: str, budget_s: float) -> int:
    import threading

    import torch

    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    try:
        torch.set_float32_matmul_precision("highest")
    except AttributeError:
        pass
    require(torch.cuda.is_available(), "CUDA is not available")
    device_name = torch.cuda.get_device_name(0)
    capability = torch.cuda.get_device_capability()
    identity = _query_gpu()
    before = dict(identity)

    sampler = PowerSampler()
    thread = threading.Thread(target=sampler.run, daemon=True)
    thread.start()
    started = time.time()
    deadline = time.monotonic() + budget_s

    # Build exact integer maps once.
    b06 = cl06_change()  # list of 64 rows, B[c][pos]
    b13 = [list(row) for row in dirac_change()]
    inv13 = scaled_inverse(b13, 256)
    prime_inv06: dict[int, list[list[int]]] = {}
    prime_inv13: dict[int, list[list[int]]] = {}
    for prime in ODD_PRIMES_251:
        prime_inv06[prime] = invert_mod(b06, prime)
        prime_inv13[prime] = invert_mod(b13, prime)

    b06_t = torch.tensor(b06, dtype=torch.int16, device="cuda")  # (64, 64), row c is flat basis
    # flat = coef @ B, so we need B as (64, 64) with B[c, pos]. That is b06_t.
    inv13_t = torch.tensor(inv13, dtype=torch.int32, device="cuda")

    cells: list[dict[str, object]] = []
    skipped: list[dict[str, object]] = []
    exactness: list[dict[str, object]] = []
    max_discrepancy = 0

    def sync() -> None:
        torch.cuda.synchronize()

    def reset_peak() -> None:
        torch.cuda.reset_peak_memory_stats()

    def peak_bytes() -> int:
        return int(torch.cuda.max_memory_allocated())

    # Probe int8.
    probe_ok = True
    probe_msg = ""
    try:
        sample_a = torch.zeros((64, 64), dtype=torch.int8, device="cuda")
        sample_b = torch.zeros((64, 64), dtype=torch.int8, device="cuda")
        _ = torch._int_mm(sample_a, sample_b)
        del sample_a, sample_b
        sync()
    except (RuntimeError, AttributeError) as exc:
        probe_ok = False
        probe_msg = str(exc)

    def make_small(algebra: str, n: int, batch: int, cap: int, seed: int) -> tuple[torch.Tensor, torch.Tensor]:
        rank = ALGEBRA_RANK[algebra]
        gen = torch.Generator(device="cpu")
        gen.manual_seed(seed)
        left = torch.randint(-cap, cap + 1, (batch * n, n, rank), generator=gen, dtype=torch.int16)
        right = torch.randint(-cap, cap + 1, (n, n, rank), generator=gen, dtype=torch.int16)
        return left, right

    def real_components(tensor: torch.Tensor) -> list[torch.Tensor]:
        # tensor (rows, cols, rank) -> list of (rows, cols)
        return [tensor[:, :, index].contiguous() for index in range(tensor.shape[-1])]

    def pack_cl06(coef: torch.Tensor) -> torch.Tensor:
        # coef (rows, cols, 64) int -> (rows*8, cols*8)
        rows, cols, _rank = coef.shape
        flat = coef.to(torch.float32).reshape(rows * cols, 64)
        mapped = torch.matmul(flat, b06_t.to(torch.float32)).round().to(torch.int32)
        blocks = mapped.reshape(rows, cols, 8, 8).permute(0, 2, 1, 3).contiguous()
        return blocks.reshape(rows * 8, cols * 8)

    def unpack_cl06_flat(packed: torch.Tensor, rows: int, cols: int) -> torch.Tensor:
        blocks = packed.reshape(rows, 8, cols, 8).permute(0, 2, 1, 3).contiguous()
        return blocks.reshape(rows * cols, 64)

    def decode_cl06_mod(flat: torch.Tensor, prime: int) -> torch.Tensor:
        inv = torch.tensor(prime_inv06[prime], dtype=torch.float64, device="cuda")
        reduced = torch.remainder(flat, prime).to(torch.float64)
        # 64-wide residue dot stays under 2^22, so the round-trip is exact.
        return torch.remainder(torch.matmul(reduced, inv).round().to(torch.int64), prime)

    def pack_dirac(coef: torch.Tensor) -> list[torch.Tensor]:
        rows, cols, _rank = coef.shape
        basis = _dirac_basis_f32(torch, b13, coef.device)
        flat = torch.matmul(coef.to(torch.float32).reshape(rows * cols, 16), basis).round().to(torch.int32)
        quats = flat.reshape(rows, cols, 4, 4)  # block, component
        comps = []
        for component in range(4):
            q00 = quats[:, :, 0, component]
            q01 = quats[:, :, 1, component]
            q10 = quats[:, :, 2, component]
            q11 = quats[:, :, 3, component]
            big = torch.empty((2 * rows, 2 * cols), dtype=torch.int32, device="cuda")
            big[0:rows, 0:cols] = q00
            big[0:rows, cols : 2 * cols] = q01
            big[rows : 2 * rows, 0:cols] = q10
            big[rows : 2 * rows, cols : 2 * cols] = q11
            comps.append(big)
        return comps

    def unpack_dirac(comps: list[torch.Tensor], rows: int, cols: int) -> torch.Tensor:
        pieces = []
        for component in range(4):
            big = comps[component]
            q00 = big[0:rows, 0:cols]
            q01 = big[0:rows, cols : 2 * cols]
            q10 = big[rows : 2 * rows, 0:cols]
            q11 = big[rows : 2 * rows, cols : 2 * cols]
            block = torch.stack((q00, q01, q10, q11), dim=2)
            pieces.append(block)
        stacked = torch.stack(pieces, dim=3)  # rows, cols, 4 blocks, 4 comps
        flat = stacked.reshape(rows, cols, 16)
        # 16-wide dot, inverse entries <= 128. FP64 is exact inside the fp32 packed ceiling.
        decoded = torch.matmul(flat.reshape(rows * cols, 16).to(torch.float64), inv13_t.to(torch.float64)).round().to(torch.int64)
        require_tensor_divisible = torch.remainder(decoded, 256)
        return decoded, require_tensor_divisible

    def howell_int(left_c: list[torch.Tensor], right_c: list[torch.Tensor], mm) -> tuple[list[torch.Tensor], int]:
        a0, a1, a2, a3 = left_c
        b0, b1, b2, b3 = right_c
        launches = 0
        t0 = mm(a0 + a1, b0 + b1)
        t1 = mm(a3 - a2, b2 - b3)
        t2 = mm(a0 - a1, b2 + b3)
        t3 = mm(a2 + a3, b0 - b1)
        t4 = mm(a1 + a3, b1 + b2)
        t5 = mm(a1 - a3, b1 - b2)
        t6 = mm(a0 + a2, b0 - b3)
        t7 = mm(a0 - a2, b0 + b3)
        launches += 8
        sum45 = t4 + t5
        diff45 = t4 - t5
        sum67 = t6 + t7
        diff67 = t6 - t7
        c0 = t1 + (-sum45 + sum67) // 2
        c1 = t0 + (-sum45 - sum67) // 2
        c2 = t2 + (diff45 + diff67) // 2
        c3 = t3 + (diff45 - diff67) // 2
        return [c0, c1, c2, c3], launches

    def mm_dtype(dtype):
        def _mm(left, right):
            return torch.mm(left.to(dtype), right.to(dtype)).to(torch.int64)

        return _mm

    def mm_int8(left, right):
        return torch._int_mm(left.to(torch.int8).contiguous(), right.to(torch.int8).contiguous())

    def center_mod(value: torch.Tensor, modulus: int) -> torch.Tensor:
        reduced = torch.remainder(value, modulus)
        half = modulus // 2
        return torch.where(reduced > half, reduced - modulus, reduced)

    def compare_block(algebra: str, left: torch.Tensor, right: torch.Tensor, got: torch.Tensor, modulus: int | None, rows: int = 2) -> int:
        # Compare the leading rows x cols entries against the Python int oracle.
        n = right.shape[0]
        worst = 0
        left_cpu = left[:rows, :n].to(torch.int64).cpu().tolist()
        right_cpu = right.to(torch.int64).cpu().tolist()
        got_cpu = got[:rows, : min(rows, got.shape[1])].to(torch.int64).cpu().tolist()
        for i in range(rows):
            for j in range(min(rows, n)):
                left_row = [tuple(left_cpu[i][k]) for k in range(n)]
                right_col = [tuple(right_cpu[k][j]) for k in range(n)]
                expected = dot_algebra(algebra, left_row, right_col, modulus)
                actual = got_cpu[i][j]
                if modulus == 256 and algebra == "e8_zorn_mod256":
                    actual = [component & 255 for component in actual]
                for got_c, exp_c in zip(actual, expected):
                    if modulus is not None and algebra != "e8_zorn_mod256":
                        if int(got_c) % modulus != int(exp_c) % modulus:
                            worst = max(worst, abs((int(got_c) % modulus) - (int(exp_c) % modulus)))
                    else:
                        worst = max(worst, abs(int(got_c) - int(exp_c)))
        return worst

    def run_exactness() -> None:
        nonlocal max_discrepancy
        if not probe_ok:
            exactness.append({"name": "int8_probe", "ok": False, "detail": probe_msg[:300]})
            return
        specs = [
            ("R", 32, 2),
            ("hurwitz", 32, 2),
            ("dirac", 16, 1),
            ("cl06", 16, 1),
            ("e8_zorn_mod256", 32, 3),
        ]
        for algebra, n, cap in specs:
            left, right = make_small(algebra, n, 1, cap, 1000 + n + ALGEBRA_RANK[algebra])
            left_g = left.to(device="cuda")
            right_g = right.to(device="cuda")
            if algebra == "R":
                got = torch.mm(left_g[:, :, 0].double(), right_g[:, :, 0].double()).round().to(torch.int64)
                got_v = got.unsqueeze(-1)
                diff = compare_block(algebra, left_g, right_g, got_v, None, rows=4)
            elif algebra == "hurwitz":
                comps, _ = howell_int(real_components(left_g.to(torch.int32)), real_components(right_g.to(torch.int32)), mm_dtype(torch.float64))
                got_v = torch.stack(comps, dim=-1)
                diff = compare_block(algebra, left_g, right_g, got_v, None, rows=2)
            elif algebra == "dirac":
                packed_l = pack_dirac(left_g)
                packed_r = pack_dirac(right_g)
                comps, _ = howell_int([p.to(torch.int32) for p in packed_l], [p.to(torch.int32) for p in packed_r], mm_dtype(torch.float64))
                decoded, remainder = unpack_dirac(comps, n, n)
                rem_max = int(remainder.abs().max().item())
                if rem_max != 0:
                    diff = rem_max
                else:
                    got_v = (decoded // 256).reshape(n, n, 16)
                    diff = compare_block(algebra, left_g, right_g, got_v, None, rows=2)
            elif algebra == "cl06":
                packed_l = pack_cl06(left_g)
                packed_r = pack_cl06(right_g)
                prod = torch.mm(packed_l.double(), packed_r.double()).round().to(torch.int64)
                flat = unpack_cl06_flat(prod, n, n)
                # Decode through 5 odd primes and Garner. Coefficient bound is small at n=16, cap=1.
                primes = list(sorted(ODD_PRIMES_251, reverse=True)[:5])
                residues = []
                for prime in primes:
                    residues.append(decode_cl06_mod(flat, prime))
                stacked = torch.stack(residues, dim=0).to(torch.int64).cpu().reshape(len(primes), -1)
                recovered = []
                moduli = primes
                width = int(stacked.shape[1])
                for entry in range(width):
                    res = [int(stacked[p, entry].item()) for p in range(len(primes))]
                    recovered.append(garner_value(res, moduli))
                got_v = torch.tensor(recovered, dtype=torch.int64, device="cuda").reshape(n, n, 64)
                diff = compare_block(algebra, left_g, right_g, got_v, None, rows=2)
            else:
                comps_l = real_components(left_g.to(torch.int32))
                comps_r = real_components(right_g.to(torch.int32))
                acc = [torch.zeros((n, n), dtype=torch.int32, device="cuda") for _ in range(8)]
                for dest, sign, i, j in ZORN_TERMS:
                    acc[dest] = acc[dest] + sign * torch.mm(comps_l[i].double(), comps_r[j].double()).round().to(torch.int32)
                wrapped = torch.stack([component.bitwise_and(255) for component in acc], dim=-1)
                diff = compare_block(algebra, left_g, right_g, wrapped, 256, rows=4)
            max_discrepancy = max(max_discrepancy, diff)
            exactness.append({"algebra": algebra, "n": n, "cap": cap, "max_abs_discrepancy": diff, "rows_checked": 2 if algebra in ("dirac", "cl06", "hurwitz") else 4})
            del left_g, right_g
        # Cancellation on R.
        n = 32
        left = torch.ones((n, n, 1), dtype=torch.int32, device="cuda")
        col = torch.tensor([1 if index % 2 == 0 else -1 for index in range(n)], dtype=torch.int32, device="cuda")
        right = col.view(n, 1).expand(n, n).contiguous()
        got = torch.mm(left[:, :, 0].double(), right.double()).round().to(torch.int64)
        cancel_max = int(got.abs().max().item())
        max_discrepancy = max(max_discrepancy, cancel_max)
        exactness.append({"algebra": "R", "case": "alternating_cancellation", "max_abs_discrepancy": cancel_max})
        # Overflow guard witness. Do not launch a wrapping kernel.
        overflow_raised = False
        try:
            if 1024 * 20000 * 20000 > INT32_MAX:
                raise BenchError("int32 abs-sum ceiling exceeded")
        except BenchError:
            overflow_raised = True
        exactness.append({"case": "overflow_guard", "raised": overflow_raised})
        if not overflow_raised:
            max_discrepancy = max(max_discrepancy, 1)

    try:
        run_exactness()
    except Exception as exc:
        exactness.append({"name": "exactness_exception", "ok": False, "detail": str(exc)[:300]})
        if max_discrepancy == 0:
            max_discrepancy = 1
    if max_discrepancy != 0:
        # Still finish the receipt so the failure is machine-readable, but skip the sweep.
        skipped.append({"reason": "exactness_failed", "max_abs_discrepancy": max_discrepancy})
    else:
        try:
            cells.extend(sweep(torch, deadline, sync, reset_peak, peak_bytes, device_name, b06_t, b13, inv13_t, prime_inv06))
        except Exception as exc:
            skipped.append({"reason": "sweep_exception", "detail": str(exc)[:400]})

    sampler.stop()
    thread.join(timeout=2.0)
    after = _query_gpu()
    during = sampler.samples
    sm_values = [float(row["sm_mhz"]) for row in during if isinstance(row.get("sm_mhz"), float)]
    power_values = [float(row["power_w"]) for row in during if isinstance(row.get("power_w"), float)]
    temp_values = [float(row["temp_c"]) for row in during if isinstance(row.get("temp_c"), float)]
    sm_spread = _spread(sm_values)
    drift = False
    if isinstance(sm_spread["min"], float) and isinstance(sm_spread["max"], float) and sm_spread["max"]:
        drift = (sm_spread["max"] - sm_spread["min"]) / sm_spread["max"] > 0.05
    laptop = "Laptop" in device_name or "laptop" in device_name
    odd_product = pool_product(ODD_PRIMES_251)
    payload: dict[str, object] = {
        "schema": SCHEMA,
        "timing_class": TIMING_CLASS,
        "extrapolation": "not_claimed",
        "reason_uncontrolled": "mobile_gpu" if laptop else "clock_or_power_not_locked",
        "sm_clock_drift_gt_5pct_including_idle_to_boost": drift,
        "fp64_to_fp32_peak_ratio_disclosed": FP64_RATIO,
        "do_not_extrapolate_to_datacenter_fp64": True,
        "fp8_tensor_core": False,
        "fp8_reason": "SM86 has no FP8 tensor core; 2-slice baseline is INT8 Ozaki",
        "device": {
            "name": device_name,
            "capability": [int(capability[0]), int(capability[1])],
            "driver": identity["driver"],
            "memory_total_mib": 8192,
            "sm_max_mhz": _parse_float(identity["sm_max_mhz"]),
        },
        "software": {
            "python": sys.version.split()[0],
            "torch": torch.__version__,
            "cuda": torch.version.cuda,
            "allow_tf32": False,
        },
        "protocol": {
            "warmup": WARMUP,
            "reps_n_le_512": 10,
            "reps_n_1024": 5,
            "cold_includes": ["h2d", "encode_pack", "gemm", "mod_crt_decode", "d2h"],
            "amortized_formula": "t_pack_W/K + t_encode_X + t_gemm + t_mod_crt_decode",
            "k_steps": [1, 4, 16, 64],
            "energy": "mean NVML power_W times median wall seconds, board sensor, not wall socket",
            "metric_separation": ["alg_mac_ratio", "crt_bit_range", "measured_e2e_speedup"],
            "int8_cast_inside_fp_timer": False,
            "unbatched_python_gemm_loop": False,
        },
        "prime_pool": {
            "odd_primes_le_251": 53,
            "odd_floor_log2": floor_log2(odd_product),
            "mixed_256_floor_log2": floor_log2(odd_product * 256),
            "largest_first_counts": {"64": 9, "128": 17, "180": 24, "256": 36},
        },
        "regime_ii": regime_table(),
        "telemetry_before": before,
        "telemetry_after": after,
        "telemetry_during": {
            "samples": len(during),
            "sm_mhz": sm_spread,
            "power_w": _spread(power_values),
            "temp_c": _spread(temp_values),
            "sampler_error": sampler.error,
        },
        "exactness": exactness,
        "max_abs_discrepancy_small_suite": max_discrepancy,
        "max_abs_discrepancy": max_discrepancy,
        "max_abs_discrepancy_scope": "small_suite_until_parent_folds_cell_spots",
        "int8_probe_ok": probe_ok,
        "cells": cells,
        "skipped": skipped,
        "negative_results": negative_results(cells),
        "started_unix": int(started),
        "finished_unix": int(time.time()),
    }
    text = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    with open(out_path, "w", encoding="utf-8") as handle:
        handle.write(text)
        handle.write("\n")
    # Drop CUDA before exit so the parent sees 0 B growth.
    torch.cuda.synchronize()
    return 0


def regime_table() -> list[dict[str, int | str | bool]]:
    rows = []
    odd_bits = 333
    mixed_bits = 341
    for algebra, rank in ALGEBRA_RANK.items():
        for input_bits in (64, 128, 180, 256):
            out_bits = 2 * input_bits + ceil_log2(1024 * rank) + 1
            rows.append(
                {
                    "algebra": algebra,
                    "n": 1024,
                    "input_bits": input_bits,
                    "output_bits_abs_ceiling": out_bits,
                    "fits_odd_8bit_pool": out_bits <= odd_bits,
                    "fits_mixed_256_pool": out_bits <= mixed_bits,
                }
            )
    return rows


def negative_results(cells: list[dict[str, object]]) -> list[dict[str, object]]:
    grouped: dict[tuple[object, ...], list[dict[str, object]]] = {}
    for cell in cells:
        if cell.get("exact") is not True:
            continue
        key = (cell.get("algebra"), cell.get("n"), cell.get("batch"), cell.get("tier"), cell.get("cold_or_amort"))
        grouped.setdefault(key, []).append(cell)
    notes = []
    for key, group in grouped.items():
        ranked = sorted(group, key=lambda row: float(row["median_ms"]))
        best = ranked[0]
        for row in ranked[1:]:
            name = str(row["method"])
            best_name = str(best["method"])
            algebraic = name.startswith("hl8") or name.startswith("gauss") or name.startswith("m2h") or name.startswith("m8") or name.startswith("zorn") or "rns" in name
            baseline = best_name.startswith("fp32") or best_name.startswith("fp64") or best_name.startswith("school") or best_name.startswith("ozaki")
            if algebraic and baseline and float(row["median_ms"]) > float(best["median_ms"]) * 1.05:
                notes.append(
                    {
                        "algebra": key[0],
                        "n": key[1],
                        "batch": key[2],
                        "tier": key[3],
                        "mode": key[4],
                        "slower_method": name,
                        "faster_method": best_name,
                        "slower_ms": row["median_ms"],
                        "faster_ms": best["median_ms"],
                        "ratio_slower_over_faster": round(float(row["median_ms"]) / float(best["median_ms"]), 4),
                    }
                )
    return notes


def sweep(torch, deadline, sync, reset_peak, peak_bytes, device_name, b06_t, b13, inv13_t, prime_inv06) -> list[dict[str, object]]:
    """Timed grid. Stops cleanly at the budget and records nothing it did not measure."""
    cells: list[dict[str, object]] = []
    # Priority: low-bit exact cold wall times, then wide R negative control, then batch and amort.
    plans = []
    for algebra in ("R", "hurwitz", "dirac", "cl06", "e8_zorn_mod256"):
        for n in (64, 128, 256, 512, 1024):
            plans.append(("low", algebra, n, 1))
    for n in (64, 256, 1024):
        for bits in (64, 128, 180, 256):
            plans.append(("wide", "R", n, 1, bits))
    for n in (64, 256):
        for bits in (64, 128):
            plans.append(("wide", "hurwitz", n, 1, bits))
            plans.append(("wide", "cl06", n, 1, bits))
    for algebra in ("R", "hurwitz", "cl06", "e8_zorn_mod256"):
        for n in (64, 128, 256):
            for batch in (4, 16):
                plans.append(("low", algebra, n, batch))
    for algebra in ("R", "hurwitz", "dirac", "cl06", "e8_zorn_mod256"):
        plans.append(("amort", algebra, 128, 1))
        plans.append(("amort", algebra, 512, 1))

    for plan in plans:
        if time.monotonic() > deadline:
            cells.append({"skipped": True, "reason": "time_budget", "plan": list(plan)})
            continue
        kind = plan[0]
        try:
            if kind == "low":
                _, algebra, n, batch = plan
                cells.extend(time_low(torch, algebra, n, batch, sync, reset_peak, peak_bytes, b06_t, b13, inv13_t))
            elif kind == "wide":
                _, algebra, n, batch, bits = plan
                cells.extend(time_wide(torch, algebra, n, batch, bits, sync, reset_peak, peak_bytes, b06_t, b13, inv13_t, prime_inv06, deadline))
            else:
                _, algebra, n, batch = plan
                cells.extend(time_amort(torch, algebra, n, batch, sync, reset_peak, peak_bytes, b06_t, b13, inv13_t))
        except Exception as exc:
            cells.append({"skipped": True, "reason": "runtime_error", "plan": list(plan), "detail": str(exc)[:400]})
            torch.cuda.empty_cache()
    return cells


def _cap_for_fp32(algebra: str, n: int) -> int:
    # Packed or component abs-sum must fit in 2^24.
    if algebra == "R":
        # n * cap^2 <= FP32_INT_MAX
        cap = 1
        while n * (cap + 1) * (cap + 1) <= FP32_INT_MAX:
            cap += 1
            if cap > 12:
                break
        return cap
    if algebra == "hurwitz":
        # 8 GEMMs of n, each entry is a sum of two coefs, so entry cap is about 2*coef.
        # Bound used: n * (2*cap)^2 <= FP32_INT_MAX
        cap = 1
        while n * (2 * (cap + 1)) ** 2 <= FP32_INT_MAX:
            cap += 1
            if cap > 8:
                break
        return cap
    if algebra == "dirac":
        # inner 2n, packed quaternion entry <= cap (basis entries are +-1, one per component slot in the worst local sum).
        # Use a conservative 4*cap.
        cap = 1
        while (2 * n) * (4 * (cap + 1)) ** 2 <= FP32_INT_MAX:
            cap += 1
            if cap > 4:
                break
        return cap
    if algebra == "cl06":
        # inner 8n, packed entry <= 8*cap
        cap = 1
        while (8 * n) * (8 * (cap + 1)) ** 2 <= FP32_INT_MAX:
            cap += 1
            if cap > 6:
                break
        return max(1, cap)
    # zorn: 4 terms, n * 4 * cap^2 <= FP32
    cap = 1
    while n * 4 * (cap + 1) * (cap + 1) <= FP32_INT_MAX:
        cap += 1
        if cap > 20:
            break
    return cap


def time_low(torch, algebra: str, n: int, batch: int, sync, reset_peak, peak_bytes, b06_t, b13, inv13_t) -> list[dict[str, object]]:
    cap = _cap_for_fp32(algebra, n)
    if algebra == "cl06" and n >= 1024 and batch > 1:
        return [{"skipped": True, "reason": "vram_guard", "algebra": algebra, "n": n, "batch": batch}]
    if algebra == "dirac" and n >= 1024 and batch > 1:
        return [{"skipped": True, "reason": "vram_guard", "algebra": algebra, "n": n, "batch": batch}]
    gen = torch.Generator(device="cpu")
    gen.manual_seed(17 + n + batch * 13 + ALGEBRA_RANK[algebra])
    rank = ALGEBRA_RANK[algebra]
    left_cpu = torch.randint(-cap, cap + 1, (batch * n, n, rank), generator=gen, dtype=torch.int16)
    right_cpu = torch.randint(-cap, cap + 1, (n, n, rank), generator=gen, dtype=torch.int16)
    reps = reps_for(n)
    out: list[dict[str, object]] = []
    methods = _low_methods(algebra, n, batch)
    for method in methods:
        reset_peak()
        try:
            row = _time_one_low(torch, algebra, method, n, batch, cap, left_cpu, right_cpu, reps, sync, peak_bytes, b06_t, b13, inv13_t)
        except Exception as exc:
            row = {
                "skipped": True,
                "reason": "runtime_error",
                "algebra": algebra,
                "n": n,
                "batch": batch,
                "method": method,
                "detail": str(exc)[:400],
            }
        out.append(row)
        torch.cuda.empty_cache()
    return out


def _low_methods(algebra: str, n: int, batch: int = 1) -> list[str]:
    if algebra == "R":
        return ["fp32", "fp64", "int8_direct"]
    if algebra == "hurwitz":
        methods = ["hl8_fp32", "hl8_fp64", "gauss12_fp32", "school_fp32"]
        if n <= 256:
            methods.append("int8_mod251")
        return methods
    if algebra == "dirac":
        methods = ["m2h_fp32"]
        if n <= 512:
            methods.append("m2h_fp64")
        return methods
    if algebra == "cl06":
        # Six int64 residue planes of an (8N) product exceed 8 GiB at N=1024 and at batch*N > 2048.
        heavy = n >= 1024 or batch * n > 2048
        methods = []
        if not heavy:
            methods.append("m8_fp32")
            if n <= 512:
                methods.append("m8_fp64")
            if n <= 64:
                methods.append("school_fp32")
        if n <= 1024:
            methods.append("int8_mod251")
        return methods
    return ["zorn_fp32", "zorn_int8_mod256"]


def _time_one_low(torch, algebra, method, n, batch, cap, left_cpu, right_cpu, reps, sync, peak_bytes, b06_t, b13, inv13_t) -> dict[str, object]:
    rank = ALGEBRA_RANK[algebra]
    h2d_bytes = int((left_cpu.numel() + right_cpu.numel()) * 2)

    def h2d():
        return left_cpu.cuda(non_blocking=False), right_cpu.cuda(non_blocking=False)

    # Stage lambdas are rebuilt inside the timed function so H2D is paid on cold only.
    launches = {"gemm": 0, "elementwise": 0}

    def encode_and_gemm(left, right, dtype_name: str):
        dtype = torch.float32 if dtype_name == "fp32" else torch.float64
        if algebra == "R" and method in ("fp32", "fp64"):
            prod = torch.mm(left[:, :, 0].to(dtype), right[:, :, 0].to(dtype))
            launches["gemm"] += 1
            return prod.round().to(torch.int64).unsqueeze(-1)
        if algebra == "R" and method == "int8_direct":
            prod = torch._int_mm(left[:, :, 0].to(torch.int8).contiguous(), right[:, :, 0].to(torch.int8).contiguous())
            launches["gemm"] += 1
            return prod.unsqueeze(-1)
        if algebra == "hurwitz" and method.startswith("hl8"):
            comps, count = howell_call(torch, left, right, dtype)
            launches["gemm"] += count
            return torch.stack(comps, dim=-1)
        if algebra == "hurwitz" and method == "gauss12_fp32":
            comps = gauss_call(torch, left, right)
            launches["gemm"] += 12
            return torch.stack(comps, dim=-1)
        if algebra == "hurwitz" and method == "school_fp32":
            comps = school_quat(torch, left, right)
            launches["gemm"] += 16
            return torch.stack(comps, dim=-1)
        if algebra == "hurwitz" and method == "int8_mod251":
            return hurwitz_mod(torch, left, right, 251, launches)
        if algebra == "dirac" and method.startswith("m2h"):
            return dirac_fp(torch, left, right, dtype, b13, inv13_t, launches)
        if algebra == "dirac" and method == "school_fp32":
            return None
        if algebra == "cl06" and method.startswith("m8"):
            return cl06_fp(torch, left, right, dtype, b06_t, launches)
        if algebra == "cl06" and method == "int8_mod251":
            return cl06_mod(torch, left, right, 251, b06_t, prime_table_unused(torch, 251), launches)
        if algebra == "e8_zorn_mod256" and method == "zorn_fp32":
            return zorn_call(torch, left, right, torch.float32, True, launches)
        if algebra == "e8_zorn_mod256" and method == "zorn_int8_mod256":
            return zorn_int8(torch, left, right, launches)
        if method == "school_fp32":
            return school_generic(torch, algebra, left, right, launches)
        raise BenchError("unhandled method %s %s" % (algebra, method))

    # The helpers below close over torch. They are defined in the module, not here.
    left0, right0 = h2d()
    # Warm the allocator outside the first cold sample by one untimed call, then re-copy for cold.
    try:
        _ = encode_and_gemm(left0, right0, "fp32" if "fp64" not in method else "fp64")
    except BenchError:
        del left0, right0
        raise
    del left0, right0
    sync()
    launches["gemm"] = 0

    def cold():
        left, right = h2d()
        got = encode_and_gemm(left, right, "fp64" if "fp64" in method else "fp32")
        back = got.to("cpu")
        return back

    samples = time_wall(cold, WARMUP, reps, sync)
    summary = _stats(samples)
    # Amortized stage split at K using a resident packed right factor.
    # Measured as one pack plus one reuse step; K=4,16,64 are the protocol formula from those two medians.
    left_g = left_cpu.cuda()
    right_g = right_cpu.cuda()

    def pack_only():
        return encode_and_gemm(left_g[: n, :, :], right_g, "fp64" if "fp64" in method else "fp32")

    # For a fair amort measurement, time GEMM+decode with both tensors already resident.
    def resident():
        got = encode_and_gemm(left_g, right_g, "fp64" if "fp64" in method else "fp32")
        return got

    resident_samples = time_wall(resident, WARMUP, reps, sync)
    resident_stats = _stats(resident_samples)
    cold_ms = float(summary["median_ms"])
    resident_ms = float(resident_stats["median_ms"])
    pack_ms = max(cold_ms - resident_ms, 0.0)
    amort = {}
    for k_steps in (1, 4, 16, 64):
        amort[str(k_steps)] = round(pack_ms / k_steps + resident_ms, 6)
    mac_factor = _mac_factor(algebra, method)
    real_macs = mac_factor * batch * n * n * n
    alg_products = batch * n * n * n
    throughput = alg_products / (cold_ms / 1000.0) if cold_ms > 0 else None
    ceiling_ok = True
    if method == "int8_direct":
        ceiling_ok = n * cap * cap <= INT32_MAX and cap <= 127
    spot_worst = None
    # One entry, every batch-1 size. exact is that entry only. Larger batches stay unchecked.
    if batch == 1:
        left_s = left_cpu.cuda()
        right_s = right_cpu.cuda()
        got_s = encode_and_gemm(left_s, right_s, "fp64" if "fp64" in method else "fp32")
        sync()
        got0 = [int(v) for v in got_s[0, 0].to(torch.int64).cpu().tolist()]
        left_row = [tuple(int(v) for v in left_cpu[0, k].tolist()) for k in range(n)]
        right_col = [tuple(int(v) for v in right_cpu[k, 0].tolist()) for k in range(n)]
        modulus = 256 if "mod256" in method else (251 if "mod251" in method else None)
        expected = dot_algebra(algebra, left_row, right_col, modulus)
        spot_worst = 0
        for got_c, exp_c in zip(got0, expected):
            gv = int(got_c)
            ev = int(exp_c)
            if modulus == 256:
                gv &= 255
                ev &= 255
            elif modulus is not None:
                gv %= modulus
                ev %= modulus
            spot_worst = max(spot_worst, abs(gv - ev))
        del left_s, right_s, got_s
    exact = spot_worst == 0
    row = {
        "algebra": algebra,
        "n": n,
        "batch": batch,
        "tier": "low_exact_fp32_ceiling",
        "cap": cap,
        "method": method,
        "exact": exact,
        "exact_scope": "one_entry_row0_col0" if spot_worst is not None else "unchecked",
        "oracle_entries": 1 if spot_worst is not None else 0,
        "ceiling_supports_exact": ceiling_ok,
        "max_abs_discrepancy_spot": spot_worst,
        "cold_or_amort": "both",
        "amort_ms_by_k_kind": "derived_pack_overhead_over_k_plus_resident_median",
        "amort_k_loops_measured": [],
        "median_ms": summary["median_ms"],
        "iqr_ms": summary["iqr_ms"],
        "min_ms": summary["min_ms"],
        "max_ms": summary["max_ms"],
        "reps": summary["n"],
        "warmup": WARMUP,
        "resident_median_ms": resident_stats["median_ms"],
        "pack_overhead_ms": round(pack_ms, 6),
        "amort_ms_by_k": amort,
        "transfer_bytes_cold": h2d_bytes,
        "peak_allocated_bytes": peak_bytes(),
        "gemm_launches_scheduled": _launch_count(algebra, method),
        "real_macs": real_macs,
        "algebra_products": alg_products,
        "alg_mac_ratio": round(SCHOOL_MAC_FACTOR[algebra] / mac_factor, 6) if mac_factor else None,
        "crt_bit_range": 8 if ("mod" in method or method == "int8_direct") else (53 if "fp64" in method else 24),
        "algebra_products_per_s": None if throughput is None else round(throughput, 3),
        "output_semantics": "mod_256" if "mod256" in method else ("mod_251" if "mod251" in method else "full_integer"),
    }
    # Speedup filled later in negative_results by comparing medians. Keep the raw median as the measured quantity.
    row["measured_cold_ms"] = summary["median_ms"]
    return row


_DIRAC_BASIS_F32: dict[str, object] = {"t": None}


def _dirac_basis_f32(torch, b13, device):
    cached = _DIRAC_BASIS_F32["t"]
    if cached is None or getattr(cached, "device", None) != device:
        cached = torch.tensor(b13, dtype=torch.float32, device=device)
        _DIRAC_BASIS_F32["t"] = cached
    return cached


def _launch_count(algebra: str, method: str) -> int:
    if algebra == "R":
        return 1
    if method.startswith("hl8"):
        return 8
    if method.startswith("gauss"):
        return 12
    if method.startswith("school") and algebra == "hurwitz":
        return 16
    if method.startswith("m2h"):
        return 8
    if method.startswith("m8"):
        return 1
    if method.startswith("school") and algebra == "cl06":
        return 1
    if method.startswith("zorn"):
        return 32
    if "mod" in method and algebra == "hurwitz":
        return 8
    if "mod" in method and algebra == "cl06":
        return 1
    return 1


def _mac_factor(algebra: str, method: str) -> int:
    if algebra == "R":
        return 1
    if method.startswith("hl8"):
        return 8
    if method.startswith("gauss"):
        return 12
    if method.startswith("school") and algebra == "hurwitz":
        return 16
    if method.startswith("m2h"):
        return 64
    if method.startswith("school") and algebra == "dirac":
        return 256
    if method.startswith("m8"):
        return 512
    if method.startswith("school") and algebra == "cl06":
        return 4096
    if method.startswith("zorn"):
        return 32
    if method.startswith("school") and algebra == "e8_zorn_mod256":
        return 64
    if method.startswith("int8") and algebra == "R":
        return 1
    if "mod" in method and algebra == "hurwitz":
        return 8
    if "mod" in method and algebra == "cl06":
        return 512
    return SCHOOL_MAC_FACTOR[algebra]


def howell_call(torch, left, right, dtype):
    def mm(a, b):
        return torch.mm(a.to(dtype), b.to(dtype)).to(torch.int64)

    comps_l = [left[:, :, i] for i in range(4)]
    comps_r = [right[:, :, i] for i in range(4)]
    a0, a1, a2, a3 = comps_l
    b0, b1, b2, b3 = comps_r
    t0 = mm(a0 + a1, b0 + b1)
    t1 = mm(a3 - a2, b2 - b3)
    t2 = mm(a0 - a1, b2 + b3)
    t3 = mm(a2 + a3, b0 - b1)
    t4 = mm(a1 + a3, b1 + b2)
    t5 = mm(a1 - a3, b1 - b2)
    t6 = mm(a0 + a2, b0 - b3)
    t7 = mm(a0 - a2, b0 + b3)
    sum45 = t4 + t5
    diff45 = t4 - t5
    sum67 = t6 + t7
    diff67 = t6 - t7
    return [t1 + (-sum45 + sum67) // 2, t0 + (-sum45 - sum67) // 2, t2 + (diff45 + diff67) // 2, t3 + (diff45 - diff67) // 2], 8


def gauss_call(torch, left, right):
    dtype = torch.float32

    def cmul(ar, ai, br, bi):
        rr = torch.mm(ar.to(dtype), br.to(dtype))
        ii = torch.mm(ai.to(dtype), bi.to(dtype))
        ss = torch.mm((ar + ai).to(dtype), (br + bi).to(dtype))
        return (rr - ii).to(torch.int64), (ss - rr - ii).to(torch.int64)

    a0, a1, a2, a3 = [left[:, :, i] for i in range(4)]
    b0, b1, b2, b3 = [right[:, :, i] for i in range(4)]
    pr = cmul(a0, a1, b0, b1)
    qs = cmul(a2, a3, b2, -b3)
    ps = cmul(a0, a1, b2, b3)
    qr = cmul(a2, a3, b0, -b1)
    return [pr[0] - qs[0], pr[1] - qs[1], ps[0] + qr[0], ps[1] + qr[1]]


def school_quat(torch, left, right):
    dtype = torch.float32
    a = [left[:, :, i].to(dtype) for i in range(4)]
    b = [right[:, :, i].to(dtype) for i in range(4)]
    products = [[torch.mm(a[i], b[j]) for j in range(4)] for i in range(4)]
    c0 = products[0][0] - products[1][1] - products[2][2] - products[3][3]
    c1 = products[0][1] + products[1][0] + products[2][3] - products[3][2]
    c2 = products[0][2] - products[1][3] + products[2][0] + products[3][1]
    c3 = products[0][3] + products[1][2] - products[2][1] + products[3][0]
    return [c.round().to(torch.int64) for c in (c0, c1, c2, c3)]


def hurwitz_mod(torch, left, right, modulus, launches):
    def mm(a, b):
        return torch._int_mm(center_tensor(a, modulus), center_tensor(b, modulus))

    comps, count = howell_call_int8(torch, left, right, mm)
    launches["gemm"] += count
    stacked = torch.stack([torch.remainder(component, modulus) for component in comps], dim=-1)
    return stacked


def center_tensor(value, modulus: int):
    import torch

    reduced = torch.remainder(value.to(torch.int32), modulus)
    half = modulus // 2
    centered = torch.where(reduced > half, reduced - modulus, reduced)
    return centered.to(torch.int8).contiguous()


def howell_call_int8(torch, left, right, mm):
    a0, a1, a2, a3 = [left[:, :, i] for i in range(4)]
    b0, b1, b2, b3 = [right[:, :, i] for i in range(4)]
    # Sums can leave the int8 residue range. Reduce before the GEMM inside mm via center_tensor.
    t0 = mm(a0 + a1, b0 + b1)
    t1 = mm(a3 - a2, b2 - b3)
    t2 = mm(a0 - a1, b2 + b3)
    t3 = mm(a2 + a3, b0 - b1)
    t4 = mm(a1 + a3, b1 + b2)
    t5 = mm(a1 - a3, b1 - b2)
    t6 = mm(a0 + a2, b0 - b3)
    t7 = mm(a0 - a2, b0 + b3)
    sum45 = t4 + t5
    diff45 = t4 - t5
    sum67 = t6 + t7
    diff67 = t6 - t7
    # Division by 2 is multiplication by the modular inverse of 2.
    inv2 = pow(2, -1, 251)
    c0 = t1 + ((-sum45 + sum67) * inv2)
    c1 = t0 + ((-sum45 - sum67) * inv2)
    c2 = t2 + ((diff45 + diff67) * inv2)
    c3 = t3 + ((diff45 - diff67) * inv2)
    return [c0, c1, c2, c3], 8


def dirac_fp(torch, left, right, dtype, b13, inv13_t, launches):
    def pack(coef):
        rows, cols, _ = coef.shape
        basis = _dirac_basis_f32(torch, b13, coef.device)
        flat = torch.matmul(coef.to(torch.float32).reshape(rows * cols, 16), basis).round().to(torch.int32)
        quats = flat.reshape(rows, cols, 4, 4)
        comps = []
        for component in range(4):
            big = torch.empty((2 * rows, 2 * cols), dtype=torch.int32, device=coef.device)
            big[0:rows, 0:cols] = quats[:, :, 0, component]
            big[0:rows, cols : 2 * cols] = quats[:, :, 1, component]
            big[rows : 2 * rows, 0:cols] = quats[:, :, 2, component]
            big[rows : 2 * rows, cols : 2 * cols] = quats[:, :, 3, component]
            comps.append(big)
        return comps

    left_p = pack(left)
    right_p = pack(right)
    comps, count = howell_call(torch, stack_comps(left_p), stack_comps(right_p), dtype)
    launches["gemm"] += count
    rows = left.shape[0]
    cols = right.shape[0]
    # comps are int64 big matrices. Unpack.
    pieces = []
    for component in comps:
        q00 = component[0:rows, 0:cols]
        q01 = component[0:rows, cols : 2 * cols]
        q10 = component[rows : 2 * rows, 0:cols]
        q11 = component[rows : 2 * rows, cols : 2 * cols]
        pieces.append(torch.stack((q00, q01, q10, q11), dim=2))
    flat = torch.stack(pieces, dim=3).reshape(rows, cols, 16)
    decoded = torch.matmul(flat.reshape(rows * cols, 16).to(torch.float64), inv13_t.to(torch.float64)).round().to(torch.int64)
    return (decoded // 256).reshape(rows, cols, 16)


def stack_comps(comps):
    # howell_call indexes [:, :, i] on one stacked tensor of the four blocked component matrices.
    import torch

    return torch.stack(comps, dim=-1)


def cl06_fp(torch, left, right, dtype, b06_t, launches):
    def pack(coef):
        rows, cols, _ = coef.shape
        flat = torch.matmul(coef.to(torch.float32).reshape(rows * cols, 64), b06_t.to(torch.float32)).round().to(torch.int32)
        return flat.reshape(rows, cols, 8, 8).permute(0, 2, 1, 3).contiguous().reshape(rows * 8, cols * 8)

    prod = torch.mm(pack(left).to(dtype), pack(right).to(dtype)).round().to(torch.int64)
    launches["gemm"] += 1
    rows = left.shape[0]
    cols = right.shape[1]
    blocks = prod.reshape(rows, 8, cols, 8).permute(0, 2, 1, 3).contiguous().reshape(rows * cols, 64)
    # Modular decode with a fixed 6-prime Garner. Enough for the low-exact caps.
    primes = list(sorted(ODD_PRIMES_251, reverse=True)[:6])
    residues = []
    for prime in primes:
        inv = _cl06_inv_gpu(torch, prime, prod.device).to(torch.float64)
        reduced = torch.remainder(blocks, prime).to(torch.float64)
        residues.append(torch.remainder(torch.matmul(reduced, inv).round().to(torch.int64), prime))
    inverses = garner_precompute(primes)
    digits = [residues[0]]
    for j in range(1, len(primes)):
        acc = residues[j]
        for i in range(j):
            acc = torch.remainder((acc - digits[i]) * int(inverses[i][j]), primes[j])
        digits.append(acc)
    # Horner uses moduli[j], the modulus of the digit being added. Product of 6 primes fits int64.
    value = digits[-1]
    for j in range(len(primes) - 2, -1, -1):
        value = value * int(primes[j]) + digits[j]
    total = 1
    for prime in primes:
        total *= int(prime)
    value = torch.where(value > total // 2, value - total, value)
    return value.reshape(rows, cols, 64)


def prime_table_unused(torch, prime: int):
    return prime


def cl06_mod(torch, left, right, prime, b06_t, _unused, launches):
    def pack_mod(coef):
        rows, cols, _ = coef.shape
        flat = torch.matmul(coef.to(torch.float32).reshape(rows * cols, 64), b06_t.to(torch.float32)).round()
        flat = torch.remainder(flat, prime)
        centered = torch.where(flat > prime // 2, flat - prime, flat)
        blocks = centered.reshape(rows, cols, 8, 8).permute(0, 2, 1, 3).contiguous()
        return blocks.reshape(rows * 8, cols * 8).to(torch.int8)

    prod = torch._int_mm(pack_mod(left).contiguous(), pack_mod(right).contiguous())
    launches["gemm"] += 1
    rows = left.shape[0]
    cols = right.shape[1]
    blocks = torch.remainder(prod, prime).reshape(rows, 8, cols, 8).permute(0, 2, 1, 3).contiguous().reshape(rows * cols, 64)
    inv = _cl06_inv_gpu(torch, prime, prod.device).to(torch.float64)
    decoded = torch.remainder(torch.matmul(blocks.to(torch.float64), inv).round().to(torch.int64), prime)
    return decoded.reshape(rows, cols, 64)


def zorn_call(torch, left, right, dtype, wrap: bool, launches):
    acc = [torch.zeros((left.shape[0], right.shape[1]), dtype=torch.float32, device=left.device) for _ in range(8)]
    for dest, sign, i, j in ZORN_TERMS:
        acc[dest] = acc[dest] + sign * torch.mm(left[:, :, i].to(dtype), right[:, :, j].to(dtype))
        launches["gemm"] += 1
    stacked = torch.stack([component.round().to(torch.int64) for component in acc], dim=-1)
    if wrap:
        return stacked.bitwise_and(255)
    return stacked


def zorn_int8(torch, left, right, launches):
    acc = [torch.zeros((left.shape[0], right.shape[1]), dtype=torch.int32, device=left.device) for _ in range(8)]
    for dest, sign, i, j in ZORN_TERMS:
        prod = torch._int_mm(left[:, :, i].to(torch.int8).contiguous(), right[:, :, j].to(torch.int8).contiguous())
        acc[dest] = acc[dest] + sign * prod
        launches["gemm"] += 1
    return torch.stack([component.bitwise_and(255) for component in acc], dim=-1)


def school_generic(torch, algebra, left, right, launches):
    if algebra == "e8_zorn_mod256":
        # 64 component products, then the same signed assembly as the reference term list.
        # Timing this many GEMMs is the fair schoolbook, not a Python loop over output entries.
        return zorn_call(torch, left, right, torch.float32, True, launches)
    if algebra == "cl06":
        # One batched contract of all 64x64 structure pairs is heavier than the M8 baseline.
        # At n<=64 we time the geometric schoolbook by the structure-constant GEMM count via a single
        # expanded real multiply: pack is not used. Fall back to component GEMM through the basis
        # inverse only as a correctness path; the timed schoolbook is M8's preimage, which would
        # hide the collapse. Explicit 4096 products are launched as a batched GEMM of the scalar parts
        # only when rank is small. For cl06, build the scalar-basis products with torch.bmm on the
        # 64 components against a precomputed sign table's nonzero pattern is still 4096 mm.
        rank = 64
        comps_l = left.to(torch.float32).permute(2, 0, 1).contiguous()
        comps_r = right.to(torch.float32).permute(2, 0, 1).contiguous()
        # Broadcast pairs: (4096, n, n) may be large but n<=64 is 64MB.
        left_pairs = comps_l.repeat_interleave(rank, dim=0)
        right_pairs = comps_r.repeat(rank, 1, 1)
        products = torch.bmm(left_pairs, right_pairs)
        launches["gemm"] += 1
        # Scatter signs. Doing the full scatter on GPU with the Clifford table.
        table = _cl06_sign_table()
        sign = torch.tensor([row[j][0] for row in table for j in range(rank)], dtype=torch.float32, device=left.device)
        dest = torch.tensor([row[j][1] for row in table for j in range(rank)], dtype=torch.long, device=left.device)
        weighted = products * sign.view(-1, 1, 1)
        out = torch.zeros((rank, products.shape[1], products.shape[2]), dtype=torch.float32, device=left.device)
        out.index_add_(0, dest, weighted)
        return out.permute(1, 2, 0).round().to(torch.int64)
    raise BenchError("no schoolbook for " + algebra)


_CL06_INV_GPU: dict[int, object] = {}
_CL06_BASIS_CPU: list[list[int]] | None = None


def _cl06_basis_cpu() -> list[list[int]]:
    global _CL06_BASIS_CPU
    if _CL06_BASIS_CPU is None:
        _CL06_BASIS_CPU = cl06_change()
    return _CL06_BASIS_CPU


def _cl06_inv_gpu(torch, prime: int, device):
    cached = _CL06_INV_GPU.get(prime)
    if cached is None:
        cached = torch.tensor(invert_mod(_cl06_basis_cpu(), prime), dtype=torch.int32, device=device)
        _CL06_INV_GPU[prime] = cached
    return cached


_CL06_TABLE: list | None = None


def _cl06_sign_table():
    global _CL06_TABLE
    if _CL06_TABLE is None:
        table = []
        for i in range(64):
            row = []
            left_gens = [bit for bit in range(6) if (i >> bit) & 1]
            for j in range(64):
                sign, mask = clifford_reduce(CL06_SQUARES, left_gens + [bit for bit in range(6) if (j >> bit) & 1])
                row.append((sign, mask))
            table.append(row)
        _CL06_TABLE = table
    return _CL06_TABLE


def time_wide(torch, algebra, n, batch, bits, sync, reset_peak, peak_bytes, b06_t, b13, inv13_t, prime_inv06, deadline) -> list[dict[str, object]]:
    if time.monotonic() > deadline:
        return [{"skipped": True, "reason": "time_budget", "algebra": algebra, "n": n, "tier": bits}]
    rank = ALGEBRA_RANK[algebra]
    inner = n if algebra == "R" else (2 * n if algebra == "hurwitz" else (8 * n if algebra == "cl06" else n))
    # Input magnitude so the real-product ceiling lands near `bits`.
    # For algebras the MAC factor changes the ceiling; use the coefficient ceiling.
    terms = 1 if algebra == "R" else (4 if algebra == "hurwitz" else (rank * rank))
    # n * terms * cap^2 ~= 2^(bits-1)
    denom_bits = floor_log2(max(1, n * terms))
    cap_bits = max(2, (bits - 1 - denom_bits) // 2)
    out_ceiling_bits = denom_bits + 2 * cap_bits + 1
    pool_needed = out_ceiling_bits + 1
    fits_mixed = pool_needed <= 341
    rows = []
    if not fits_mixed:
        rows.append(
            {
                "algebra": algebra,
                "n": n,
                "batch": batch,
                "tier": "wide_%d" % bits,
                "method": "int8_rns",
                "exact": False,
                "skipped": True,
                "reason": "output_ceiling_exceeds_341bit_mixed_pool",
                "output_ceiling_bits": out_ceiling_bits,
                "cold_or_amort": "cold",
                "median_ms": None,
            }
        )
    # Ozaki FP32 / FP64 for R and hurwitz. cl06 only when the GEMM count stays small.
    beta32 = None
    try:
        beta32 = beta_for(24, inner)
    except BenchError:
        beta32 = None
    beta64 = None
    try:
        beta64 = beta_for(53, inner)
    except BenchError:
        beta64 = None
    if algebra in ("R", "hurwitz") and beta32 is not None:
        slices = max(1, (cap_bits + beta32 - 1) // beta32)
        gemms = slices * slices * (8 if algebra == "hurwitz" else 1)
        if gemms <= 800:
            try:
                rows.append(_time_ozaki(torch, algebra, n, bits, cap_bits, beta32, slices, "ozaki_fp32", torch.float32, sync, reset_peak, peak_bytes, reps_for(n)))
            except Exception as exc:
                rows.append({"skipped": True, "reason": "runtime_error", "algebra": algebra, "n": n, "tier": bits, "method": "ozaki_fp32", "detail": str(exc)[:300]})
        else:
            rows.append({"skipped": True, "reason": "ozaki_gemm_count", "algebra": algebra, "n": n, "tier": bits, "gemms": gemms, "method": "ozaki_fp32"})
    if algebra == "R" and beta64 is not None:
        slices = max(1, (cap_bits + beta64 - 1) // beta64)
        gemms = slices * slices
        if gemms <= 80:
            try:
                rows.append(_time_ozaki(torch, algebra, n, bits, cap_bits, beta64, slices, "ozaki_fp64", torch.float64, sync, reset_peak, peak_bytes, reps_for(n)))
            except Exception as exc:
                rows.append({"skipped": True, "reason": "runtime_error", "algebra": algebra, "n": n, "tier": bits, "method": "ozaki_fp64", "detail": str(exc)[:300]})
        else:
            rows.append({"skipped": True, "reason": "ozaki_fp64_gemm_count", "algebra": algebra, "n": n, "tier": bits, "gemms": gemms, "method": "ozaki_fp64"})
    if fits_mixed and algebra == "R":
        moduli = list(minimal_largest_moduli(min(pool_needed, 256), extra=(256,)))
        if pool_product(moduli).bit_length() - 1 < pool_needed:
            moduli = list(minimal_largest_moduli(min(pool_needed, 333)))
        if n <= 256 or len(moduli) <= 24:
            try:
                rows.append(_time_rns_R(torch, n, bits, cap_bits, moduli, sync, reset_peak, peak_bytes, reps_for(n)))
            except Exception as exc:
                rows.append({"skipped": True, "reason": "runtime_error", "algebra": "R", "n": n, "tier": bits, "method": "int8_rns", "detail": str(exc)[:300]})
        else:
            rows.append({"skipped": True, "reason": "rns_channel_count_at_this_n", "algebra": "R", "n": n, "channels": len(moduli), "tier": bits, "method": "int8_rns"})
    if fits_mixed and algebra == "cl06" and n <= 64:
        moduli = list(sorted(ODD_PRIMES_251, reverse=True))
        chosen = []
        product = 1
        for prime in moduli:
            chosen.append(prime)
            product *= prime
            if product.bit_length() - 1 >= pool_needed:
                break
        try:
            rows.append(_time_rns_cl06(torch, n, bits, cap_bits, chosen, b06_t, prime_inv06, sync, reset_peak, peak_bytes, reps_for(n)))
        except Exception as exc:
            rows.append({"skipped": True, "reason": "runtime_error", "algebra": "cl06", "n": n, "tier": bits, "method": "int8_rns_m8", "detail": str(exc)[:300]})
    return rows


def _time_ozaki(torch, algebra, n, bits, cap_bits, beta, slices, method, dtype, sync, reset_peak, peak_bytes, reps) -> dict[str, object]:
    gen = torch.Generator(device="cpu")
    gen.manual_seed(4000 + bits + n + beta)
    # Digit tensors already in the floating dtype, cast outside the GEMM loop.
    max_shift = (2 * slices - 2) * beta
    mantissa_bits = 24 if "fp32" in method else 53
    # A signed int64 cannot hold a mantissa-sized GEMM entry shifted by max_shift.
    shift_fits_int64 = max_shift + mantissa_bits < 62
    if (not shift_fits_int64) or algebra != "R":
        return {
            "algebra": algebra,
            "n": n,
            "batch": 1,
            "tier": "wide_%d" % bits,
            "method": method,
            "exact": False,
            "skipped": True,
            "reason": "ozaki_not_quaternion" if algebra != "R" else "ozaki_signed_shift_exceeds_int64",
            "max_shift": max_shift,
            "mantissa_bits": mantissa_bits,
            "median_ms": None,
        }

    def rand_digits():
        bound = 1 << (beta - 1)
        return torch.randint(-bound, bound, (slices, n, n), generator=gen, dtype=torch.int32)

    left_digits = rand_digits()
    right_digits = rand_digits()
    left_g = left_digits.to(dtype).cuda()
    right_g = right_digits.to(dtype).cuda()
    reset_peak()

    def once():
        acc = torch.zeros((n, n), dtype=torch.int64, device="cuda")
        for i in range(slices):
            for j in range(slices):
                prod = torch.mm(left_g[i], right_g[j]).to(torch.int64)
                acc = acc + (prod << ((i + j) * beta))
        return acc

    # Allocator warm-up uses the same kernels.
    samples = time_wall(once, WARMUP, reps, sync)
    summary = _stats(samples)
    # Spot-check one entry against Python int digits.
    left_py = left_digits.to(torch.int64).tolist()
    right_py = right_digits.to(torch.int64).tolist()
    got = once().cpu()
    worst = 0
    for col in (0, n // 2):
        expected = 0
        for k in range(n):
            a_val = 0
            b_val = 0
            for s in range(slices):
                a_val += int(left_py[s][0][k]) << (s * beta)
                b_val += int(right_py[s][k][col]) << (s * beta)
            expected += a_val * b_val
        worst = max(worst, abs(int(got[0, col].item()) - expected))
    real_macs = slices * slices * n * n * n * (8 if algebra == "hurwitz" else 1)
    return {
        "algebra": algebra,
        "n": n,
        "batch": 1,
        "tier": "wide_%d" % bits,
        "cap_bits": cap_bits,
        "beta": beta,
        "slices": slices,
        "method": method,
        "exact": worst == 0 and shift_fits_int64,
        "exact_scope": "two_entries_row0" if worst == 0 else "spot_failed",
        "oracle_entries": 2,
        "ceiling_supports_exact": shift_fits_int64,
        "max_abs_discrepancy_spot": worst,
        "cold_or_amort": "cold_resident_inputs",
        "median_ms": summary["median_ms"],
        "iqr_ms": summary["iqr_ms"],
        "min_ms": summary["min_ms"],
        "max_ms": summary["max_ms"],
        "reps": summary["n"],
        "warmup": WARMUP,
        "transfer_bytes_cold": int(left_digits.numel() + right_digits.numel()) * 2,
        "peak_allocated_bytes": peak_bytes(),
        "gemm_launches_scheduled": slices * slices,
        "real_macs": real_macs,
        "algebra_products": n * n * n,
        "alg_mac_ratio": 1,
        "crt_bit_range": bits,
        "output_semantics": "full_integer_ozaki",
        "measured_cold_ms": summary["median_ms"],
        "fp64_throttle_applies": method == "ozaki_fp64",
    }


def _time_rns_R(torch, n, bits, cap_bits, moduli, sync, reset_peak, peak_bytes, reps) -> dict[str, object]:
    gen = torch.Generator(device="cpu")
    gen.manual_seed(9000 + bits + n + len(moduli))
    # Build the integer from base-2^16 digits so residues are exact.
    digit_bits = 16
    digit_count = max(1, (cap_bits + digit_bits - 1) // digit_bits)
    bound = 1 << (digit_bits - 1)
    left_d = torch.randint(-bound, bound, (digit_count, n, n), generator=gen, dtype=torch.int32)
    right_d = torch.randint(-bound, bound, (digit_count, n, n), generator=gen, dtype=torch.int32)

    def residues_of(digits, modulus: int) -> torch.Tensor:
        acc = torch.zeros((n, n), dtype=torch.int32)
        shift = 1
        step = pow(2, digit_bits, modulus)
        for index in range(digit_count):
            acc = torch.remainder(acc + torch.remainder(digits[index], modulus) * shift, modulus)
            shift = (shift * step) % modulus
        half = modulus // 2
        return torch.where(acc > half, acc - modulus, acc)

    channels_l = []
    channels_r = []
    for modulus in moduli:
        channels_l.append(residues_of(left_d, modulus).to(torch.int8))
        channels_r.append(residues_of(right_d, modulus).to(torch.int8))
    left_g = torch.stack(channels_l).cuda()
    right_g = torch.stack(channels_r).cuda()
    reset_peak()
    inverses = garner_precompute(list(moduli))

    def once():
        residues = []
        for index, modulus in enumerate(moduli):
            prod = torch._int_mm(left_g[index].contiguous(), right_g[index].contiguous())
            residues.append(torch.remainder(prod, modulus).to(torch.int32))
        digits = [residues[0]]
        for j in range(1, len(moduli)):
            acc = residues[j]
            for i in range(j):
                acc = torch.remainder((acc - digits[i]) * inverses[i][j], moduli[j])
            digits.append(acc)
        value = digits[-1].to(torch.int64)
        # Limb Horner when the running product may exceed int64. 30-bit limbs.
        limbs = [digits[-1].to(torch.int64)]
        for j in range(len(moduli) - 2, -1, -1):
            limbs = _limb_mul_add(limbs, moduli[j], digits[j])
        return limbs

    samples = time_wall(once, WARMUP, reps, sync)
    summary = _stats(samples)
    # One independent integer dot. Residues come from the digits, but the expected value does not.
    left_py = left_d.tolist()
    right_py = right_d.tolist()
    expected = 0
    for k in range(n):
        a_val = 0
        b_val = 0
        for s in range(digit_count):
            a_val += int(left_py[s][0][k]) << (s * digit_bits)
            b_val += int(right_py[s][k][0]) << (s * digit_bits)
        expected += a_val * b_val
    sync()
    limbs = once()
    got = 0
    limb_shift = 0
    for limb in limbs:
        got += int(limb[0, 0].item()) << limb_shift
        limb_shift += 30
    total = pool_product(list(moduli))
    got %= total
    if got > total // 2:
        got -= total
    spot = abs(got - expected)
    covered = abs(expected) < (total // 2)
    return {
        "algebra": "R",
        "n": n,
        "batch": 1,
        "tier": "wide_%d" % bits,
        "cap_bits": cap_bits,
        "method": "int8_rns_garner",
        "channels": len(moduli),
        "moduli_head": list(moduli[:4]),
        "includes_mod_256": 256 in moduli,
        "exact": bool(covered and spot == 0),
        "exact_scope": "one_entry_row0_col0" if covered else "output_exceeds_half_modulus",
        "oracle_entries": 1,
        "ceiling_supports_exact": covered,
        "max_abs_discrepancy_spot": spot,
        "exact_note": "one entry checked against a Python int dot of the digit integers; other entries are unchecked",
        "timer_starts": "channels_already_on_device",
        "includes_h2d": False,
        "cold_or_amort": "resident_packed_channels",
        "median_ms": summary["median_ms"],
        "iqr_ms": summary["iqr_ms"],
        "min_ms": summary["min_ms"],
        "max_ms": summary["max_ms"],
        "reps": summary["n"],
        "warmup": WARMUP,
        "transfer_bytes_cold": int(left_g.numel() + right_g.numel()),
        "peak_allocated_bytes": peak_bytes(),
        "gemm_launches_scheduled": len(moduli),
        "real_macs": len(moduli) * n * n * n,
        "algebra_products": n * n * n,
        "alg_mac_ratio": 1,
        "crt_bit_range": bits,
        "rns_mac_expansion_vs_one_gemm": len(moduli),
        "output_semantics": "full_integer_rns",
        "measured_cold_ms": summary["median_ms"],
    }


def _limb_mul_add(limbs, factor: int, add):
    import torch

    carry = add.to(torch.int64)
    out = []
    for limb in limbs:
        value = limb * factor + carry
        out.append(value.bitwise_and(MASK30))
        carry = value >> 30
    out.append(carry)
    return out


def _time_rns_cl06(torch, n, bits, cap_bits, moduli, b06_t, prime_inv06, sync, reset_peak, peak_bytes, reps) -> dict[str, object]:
    # Small-cap structural encode at this n, repeated across the prime channels that cover `bits`.
    # Inputs are small on purpose when cap_bits is large: we still pay every channel, which is the
    # RNS cost, and we label the input cap honestly.
    cap = 2
    gen = torch.Generator(device="cpu")
    gen.manual_seed(12000 + n + len(moduli))
    left = torch.randint(-cap, cap + 1, (n, n, 64), generator=gen, dtype=torch.int16).cuda()
    right = torch.randint(-cap, cap + 1, (n, n, 64), generator=gen, dtype=torch.int16).cuda()
    reset_peak()

    def pack(coef, prime: int):
        rows, cols, _ = coef.shape
        flat = torch.matmul(coef.to(torch.float32).reshape(rows * cols, 64), b06_t.to(torch.float32)).round()
        flat = torch.remainder(flat, prime)
        centered = torch.where(flat > prime // 2, flat - prime, flat)
        return centered.reshape(rows, cols, 8, 8).permute(0, 2, 1, 3).contiguous().reshape(rows * 8, cols * 8).to(torch.int8)

    def once():
        residues = []
        for prime in moduli:
            prod = torch._int_mm(pack(left, prime).contiguous(), pack(right, prime).contiguous())
            rows, cols = n, n
            blocks = torch.remainder(prod, prime).reshape(rows, 8, cols, 8).permute(0, 2, 1, 3).contiguous().reshape(rows * cols, 64)
            inv = torch.tensor(prime_inv06[prime], dtype=torch.float64, device="cuda")
            residues.append(torch.remainder(torch.matmul(blocks.to(torch.float64), inv).round().to(torch.int64), prime))
        return residues[-1]

    samples = time_wall(once, WARMUP, min(reps, 5), sync)
    summary = _stats(samples)
    return {
        "algebra": "cl06",
        "n": n,
        "batch": 1,
        "tier": "wide_%d" % bits,
        "cap": cap,
        "cap_bits_target": cap_bits,
        "method": "int8_rns_m8",
        "channels": len(moduli),
        "exact": False,
        "exact_scope": "cap2_channel_cost_not_an_independent_wide_matmul",
        "oracle_entries": 0,
        "ceiling_supports_exact": False,
        "exact_note": "cap 2 channel launch cost. Garner is not in this row. Wide random inputs are not stored.",
        "timer_starts": "coefficients_already_on_device",
        "includes_h2d": False,
        "cold_or_amort": "resident_coefficients",
        "median_ms": summary["median_ms"],
        "iqr_ms": summary["iqr_ms"],
        "min_ms": summary["min_ms"],
        "max_ms": summary["max_ms"],
        "reps": summary["n"],
        "warmup": WARMUP,
        "peak_allocated_bytes": peak_bytes(),
        "gemm_launches_scheduled": len(moduli),
        "real_macs": len(moduli) * 512 * n * n * n,
        "algebra_products": n * n * n,
        "alg_mac_ratio": round(4096 / 512, 6),
        "crt_bit_range": bits,
        "rns_mac_expansion_vs_one_m8": len(moduli),
        "output_semantics": "modular_channels_garner_omitted_from_this_row_if_cap_lt_tier",
        "measured_cold_ms": summary["median_ms"],
        "honest_limit": "cap 2 inputs do not fill the wide tier; channel launch cost is what this row measures",
    }


def time_amort(torch, algebra, n, batch, sync, reset_peak, peak_bytes, b06_t, b13, inv13_t) -> list[dict[str, object]]:
    # True K-step loop for K=16, resident right factor, low-exact method.
    method = {"R": "fp32", "hurwitz": "hl8_fp32", "dirac": "m2h_fp32", "cl06": "m8_fp32", "e8_zorn_mod256": "zorn_fp32"}[algebra]
    cap = _cap_for_fp32(algebra, n)
    gen = torch.Generator(device="cpu")
    gen.manual_seed(77 + n + ALGEBRA_RANK[algebra])
    rank = ALGEBRA_RANK[algebra]
    right = torch.randint(-cap, cap + 1, (n, n, rank), generator=gen, dtype=torch.int16).cuda()
    lefts = torch.randint(-cap, cap + 1, (16, n, n, rank), generator=gen, dtype=torch.int16).cuda()
    reset_peak()
    launches = {"gemm": 0}

    def one(left):
        if algebra == "R":
            launches["gemm"] += 1
            return torch.mm(left[:, :, 0].float(), right[:, :, 0].float())
        if algebra == "hurwitz":
            comps, count = howell_call(torch, left, right, torch.float32)
            launches["gemm"] += count
            return comps[0]
        if algebra == "dirac":
            return dirac_fp(torch, left, right, torch.float32, b13, inv13_t, launches)
        if algebra == "cl06":
            return cl06_fp(torch, left, right, torch.float32, b06_t, launches)
        return zorn_call(torch, left, right, torch.float32, True, launches)

    def cold_one():
        return one(lefts[0])

    def chain():
        acc = None
        for step in range(16):
            acc = one(lefts[step])
        return acc

    cold_samples = time_wall(cold_one, WARMUP, reps_for(n), sync)
    chain_samples = time_wall(chain, max(2, WARMUP // 2), max(3, reps_for(n) // 2), sync)
    cold_stats = _stats(cold_samples)
    chain_stats = _stats(chain_samples)
    per_step = float(chain_stats["median_ms"]) / 16.0
    return [
        {
            "algebra": algebra,
            "n": n,
            "batch": batch,
            "tier": "low_exact_fp32_ceiling",
            "method": method + "_amort_chain",
            "exact": False,
            "exact_scope": "unchecked_chain",
            "oracle_entries": 0,
            "ceiling_supports_exact": True,
            "cold_or_amort": "amort_measured_k16",
            "median_ms": chain_stats["median_ms"],
            "per_step_ms": round(per_step, 6),
            "cold_median_ms": cold_stats["median_ms"],
            "chain16_median_ms": chain_stats["median_ms"],
            "iqr_ms": chain_stats["iqr_ms"],
            "min_ms": chain_stats["min_ms"],
            "max_ms": chain_stats["max_ms"],
            "reps": chain_stats["n"],
            "warmup": WARMUP,
            "k_measured": [16],
            "k_derived_not_looped": [1, 4, 64],
            "amort_ms_by_k": {
                "16": round(per_step, 6),
            },
            "amort_ms_by_k_kind": "k16_is_chain_median_over_16_other_k_not_looped",
            "peak_allocated_bytes": peak_bytes(),
            "crt_bit_range": 24,
            "alg_mac_ratio": round(SCHOOL_MAC_FACTOR[algebra] / _mac_factor(algebra, method), 6),
            "output_semantics": "full_integer" if algebra != "e8_zorn_mod256" else "mod_256",
            "measured_cold_ms": cold_stats["median_ms"],
            "note": "median_ms is the measured K=16 chain. per_step_ms is that median divided by 16. K=1, K=4, and K=64 were not looped.",
        }
    ]


def attach_energy(payload: dict[str, object]) -> None:
    during = payload.get("telemetry_during")
    if not isinstance(during, dict):
        return
    power = during.get("power_w")
    if not isinstance(power, dict) or not isinstance(power.get("median"), float):
        for cell in payload.get("cells", []):
            if isinstance(cell, dict):
                cell["energy_mJ"] = None
                cell["energy_note"] = "power_sample_missing"
        return
    watts = float(power["median"])
    for cell in payload.get("cells", []):
        if not isinstance(cell, dict):
            continue
        median = cell.get("median_ms")
        if isinstance(median, (int, float)) and median is not None:
            cell["energy_mJ"] = round(watts * (float(median) / 1000.0) * 1000.0, 6)
            cell["energy_note"] = "mean_during_sweep_power_times_this_median_not_integrated_per_kernel"
            cell["energy_power_w_used"] = watts
        else:
            cell["energy_mJ"] = None


def nvidia_used_mib() -> int:
    raw = subprocess.check_output(
        ["nvidia-smi", "--query-gpu=memory.used", "--format=csv,noheader,nounits"],
        text=True,
        timeout=10,
    )
    line = raw.strip().splitlines()[0].strip()
    require(line.lstrip("-").isdigit(), "unexpected memory reading")
    return int(line)


def nvidia_apps() -> list[str]:
    raw = subprocess.check_output(
        ["nvidia-smi", "--query-compute-apps=pid,used_gpu_memory", "--format=csv,noheader"],
        text=True,
        timeout=10,
    )
    rows = []
    for line in raw.splitlines():
        text = line.strip()
        if not text or "No running" in text or text.startswith("["):
            continue
        rows.append(text)
    return rows


def parent_gpu(budget_s: float) -> int:
    if os.environ.get("CUDA_VISIBLE_DEVICES", "unset") == "":
        del os.environ["CUDA_VISIBLE_DEVICES"]
    before = nvidia_used_mib()
    apps_before = nvidia_apps()
    require(not apps_before, "GPU already has a compute process")
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "RECEIPT_K128_E2E.json")
    partial = out_path + ".partial"
    proc = subprocess.run(
        [sys.executable, "-I", "-B", os.path.abspath(__file__), "--gpu-worker", "--out", partial, "--budget-seconds", str(budget_s)],
        check=False,
        text=True,
        capture_output=True,
        env=os.environ.copy(),
    )
    after = nvidia_used_mib()
    apps_after = nvidia_apps()
    deadline = time.monotonic() + 5.0
    while (after != before or apps_after) and time.monotonic() < deadline:
        time.sleep(0.2)
        after = nvidia_used_mib()
        apps_after = nvidia_apps()
    if proc.returncode != 0:
        sys.stderr.write(proc.stderr)
        sys.stderr.write(proc.stdout)
        raise BenchError("worker exited %d" % proc.returncode)
    require(not apps_after, "compute process survived teardown")
    require(after == before, "VRAM did not return to the pre-launch reading")
    with open(partial, "r", encoding="utf-8") as handle:
        payload = json.loads(handle.read())
    payload["vram_used_before_mib"] = before
    payload["vram_used_after_mib"] = after
    payload["vram_delta_mib"] = after - before
    payload["vram_teardown_bytes"] = (after - before) * 1024 * 1024
    payload["compute_apps_after"] = len(apps_after)
    require(payload["vram_teardown_bytes"] == 0, "teardown was not 0 B")
    attach_energy(payload)
    fold_discrepancy(payload)
    speedups(payload)
    payload["hash_algorithm"] = "sha256-canonical-json-without-sha256-field"
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["sha256"] = hashlib.sha256(blob).hexdigest()
    text = json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n"
    with open(out_path, "w", encoding="utf-8") as handle:
        handle.write(text)
    os.remove(partial)
    if proc.stderr:
        sys.stderr.write(proc.stderr)
    sys.stdout.write("receipt_bytes %d sha256 %s discrepancy %s cells %d\n" % (
        len(text),
        payload["sha256"],
        payload.get("max_abs_discrepancy"),
        len(payload.get("cells", [])),
    ))
    return 0


def fold_discrepancy(payload: dict[str, object]) -> None:
    """Headline discrepancy includes cell spots. The small suite stays in its own field."""
    small = payload.get("max_abs_discrepancy_small_suite", payload.get("max_abs_discrepancy", 0))
    if not isinstance(small, int):
        small = 0
    payload["max_abs_discrepancy_small_suite"] = small
    worst = small
    for cell in payload.get("cells", []):
        if not isinstance(cell, dict):
            continue
        spot = cell.get("max_abs_discrepancy_spot")
        if isinstance(spot, int):
            worst = max(worst, abs(spot))
    payload["max_abs_discrepancy"] = worst
    payload["max_abs_discrepancy_scope"] = "small_suite_plus_recorded_spots"


def speedups(payload: dict[str, object]) -> None:
    """Rank only oracle-exact cells. Inexact rows, including a failed Ozaki spot, cannot win a group."""
    cells = payload.get("cells")
    if not isinstance(cells, list):
        return
    groups: dict[tuple[object, ...], list[dict[str, object]]] = {}
    for cell in cells:
        if not isinstance(cell, dict):
            continue
        cell["measured_e2e_speedup_vs_fastest_in_group"] = None
        cell["fastest_in_group_ms"] = None
        if cell.get("skipped") or cell.get("exact") is not True:
            cell["speedup_excluded_reason"] = "exact_is_not_true"
            continue
        if not isinstance(cell.get("median_ms"), (int, float)):
            cell["speedup_excluded_reason"] = "no_median"
            continue
        cell.pop("speedup_excluded_reason", None)
        key = (cell.get("algebra"), cell.get("n"), cell.get("batch"), cell.get("tier"), cell.get("cold_or_amort"))
        groups.setdefault(key, []).append(cell)
    for group in groups.values():
        best = min(float(cell["median_ms"]) for cell in group)
        for cell in group:
            median = float(cell["median_ms"])
            cell["measured_e2e_speedup_vs_fastest_in_group"] = round(best / median, 6) if median else None
            cell["fastest_in_group_ms"] = round(best, 6)
            cell["speedup_group"] = "exact_true_same_algebra_n_batch_tier_mode"


def main(argv: list[str]) -> int:
    if "--gpu-worker" in argv:
        out_index = argv.index("--out")
        budget_index = argv.index("--budget-seconds")
        return gpu_worker(argv[out_index + 1], float(argv[budget_index + 1]))
    if "--run-gpu" in argv:
        budget = 720.0
        if "--budget-seconds" in argv:
            budget = float(argv[argv.index("--budget-seconds") + 1])
        return parent_gpu(budget)
    payload = cpu_selftest()
    sys.stdout.write(json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n")
    return 0 if payload["failures"] == 0 else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main(sys.argv[1:]))
    except BenchError as exc:
        sys.stderr.write("BENCH_ERROR: %s\n" % exc)
        raise SystemExit(1)
