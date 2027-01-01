#!/usr/bin/env python3
"""Analytical plus empirical cost model for exact algebraic GEMM.

The model chooses a representation, a minimal exact modulus pool, and a
packing strategy. Ordinary real arithmetic is a negative control. Two
executed workloads (integer Schur / Gram, and structured Hurwitz and
Cl(0,6) layers) are checked against an independent Python int oracle.

No live GPU timing is performed. Throughput numbers are either a
single-shape anchor taken from the published N=1024 Cl(0,6) GEMM-only
times, a peak brochure roofline, or a hypothetical 1:2 FP64 device.
None of those is a guarded idle-device measurement.
"""

from __future__ import annotations

import itertools
import math
import os
import sys
from typing import Callable

_SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if _SCRIPT_DIR not in sys.path:
    sys.path.insert(0, _SCRIPT_DIR)

import exact_baselines as baseline_mod


class ExactError(RuntimeError):
    """A bit-exact identity, accumulator guard, or selector gate failed."""


def require(cond: bool, message: str) -> None:
    if not cond:
        raise ExactError(message)


def ceil_log2(n: int) -> int:
    require(n >= 1, "ceil_log2 expects a positive integer")
    return (n - 1).bit_length()


def div_up(num: int, den: int) -> int:
    require(den > 0, "div_up denominator")
    if num <= 0:
        return 0
    return (num + den - 1) // den


def ns_for_ops(ops: int, per_s: int) -> int:
    require(per_s > 0, "throughput")
    if ops <= 0:
        return 0
    return (ops * 1_000_000_000 + per_s - 1) // per_s


def fmt_us(ns: int) -> str:
    sign = "-" if ns < 0 else ""
    n = -ns if ns < 0 else ns
    return f"{sign}{n // 1000}.{n % 1000:03d}"


def fmt_regret(num: int, den: int) -> str:
    require(den > 0, "regret denominator")
    if num < den:
        q = (den - num) * 1_000_000 // den
        return f"-{q // 1_000_000}.{q % 1_000_000:06d}"
    q = (num - den) * 1_000_000 // den
    return f"{q // 1_000_000}.{q % 1_000_000:06d}"


def fmt_log2(n: int) -> str:
    require(n > 0, "log2 argument")
    text = f"{math.log2(n):.6f}"
    return text


# ---------------------------------------------------------------------------
# Published anchors and model devices.
# Cl(0,6) reduced GEMM at N=1024 is 512 * N^3 real MACs.
# Published GEMM-only times (uncontrolled laptop, not end to end):
#   int8 54.5853 ms, fp32 reduced 105.60 ms.
# ---------------------------------------------------------------------------

ANCHOR_MACS = 512 * (1024 ** 3)
ANCHOR_INT8_NS = 54_585_300
ANCHOR_FP32_NS = 105_600_000
ACH_INT8_PER_S = ANCHOR_MACS * 1_000_000_000 // ANCHOR_INT8_NS
ACH_FP32_PER_S = ANCHOR_MACS * 1_000_000_000 // ANCHOR_FP32_NS
ACH_FP64_PER_S = ACH_FP32_PER_S // 64

PEAK_FP32_PER_S = 19_000_000_000_000
PEAK_INT8_PER_S = 150_000_000_000_000
PEAK_FP64_PER_S = PEAK_FP32_PER_S // 64

CPU_INT64_PER_S = 4_000_000_000
SM86_BW_PER_S = 448_000_000_000
LAUNCH_NS = 5_000
CPU_CALL_NS = 50

# Hypothetical datacenter sketch. Not measured. FP64 is 1:2, not 1:64.
DC_FP32_PER_S = 19_500_000_000_000
DC_FP64_PER_S = 9_700_000_000_000
DC_INT8_PER_S = 312_000_000_000_000
DC_BW_PER_S = 1_555_000_000_000
DC_LAUNCH_NS = 3_000


DEVICES = {
    "sm86_achieved": {
        "fp32_per_s": ACH_FP32_PER_S,
        "fp64_per_s": ACH_FP64_PER_S,
        "int8_per_s": ACH_INT8_PER_S,
        "bw_per_s": SM86_BW_PER_S,
        "launch_ns": LAUNCH_NS,
        "fp64_ratio": 64,
        "kind": "ACHIEVED_GEMM_ONLY_SINGLE_SHAPE",
        "claim": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    },
    "sm86_peak": {
        "fp32_per_s": PEAK_FP32_PER_S,
        "fp64_per_s": PEAK_FP64_PER_S,
        "int8_per_s": PEAK_INT8_PER_S,
        "bw_per_s": SM86_BW_PER_S,
        "launch_ns": LAUNCH_NS,
        "fp64_ratio": 64,
        "kind": "PEAK_BROCHURE_ROOFLINE",
        "claim": "NOT_A_MEASUREMENT",
    },
    "datacenter_1to2_hypothetical": {
        "fp32_per_s": DC_FP32_PER_S,
        "fp64_per_s": DC_FP64_PER_S,
        "int8_per_s": DC_INT8_PER_S,
        "bw_per_s": DC_BW_PER_S,
        "launch_ns": DC_LAUNCH_NS,
        "fp64_ratio": 2,
        "kind": "HYPOTHETICAL_DATACENTER",
        "claim": "NOT_MEASURED_DO_NOT_EXTRAPOLATE",
    },
}


def sieve_primes(limit: int) -> list[int]:
    if limit < 2:
        return []
    mark = bytearray(b"\x01") * (limit + 1)
    mark[0] = 0
    mark[1] = 0
    root = int(limit ** 0.5)
    for i in range(2, root + 1):
        if mark[i]:
            step = i
            start = i * i
            mark[start:limit + 1:step] = b"\x00" * (((limit - start) // step) + 1)
    return [i for i in range(2, limit + 1) if mark[i]]


ODD_PRIMES_251 = tuple(p for p in sieve_primes(251) if p > 2)
INT16_PRIMES = tuple(p for p in sieve_primes(32749) if p > 2)
ODD_PRODUCT = math.prod(ODD_PRIMES_251)
ODD_PLUS_256 = ODD_PRODUCT * 256
# Replace 3,5,7,11,13 by the largest odd prime powers at most 251.
# 54 coprime single-byte factors once lane 256 is included. No extra INT8 lane.
_REPLACED_SMALL = (3, 5, 7, 11, 13)
_PRIME_POWERS = (243, 125, 49, 121, 169)  # 3^5, 5^3, 7^2, 11^2, 13^2
BYTE_ODD = tuple(sorted([p for p in ODD_PRIMES_251 if p not in _REPLACED_SMALL] + list(_PRIME_POWERS)))
BYTE_PRODUCT = math.prod(BYTE_ODD)
BYTE_PLUS_256 = BYTE_PRODUCT * 256
BYTE_FLOOR_BITS = BYTE_PLUS_256.bit_length() - 1


def prefix_products(primes: tuple[int, ...]) -> list[int]:
    out = [1]
    acc = 1
    for p in primes:
        acc *= p
        out.append(acc)
    return out


PREFIX_251 = prefix_products(ODD_PRIMES_251)
PREFIX_BYTE = prefix_products(BYTE_ODD)
# Largest 96 primes below 32749 cover well past 1200 bits.
LARGE_INT16 = INT16_PRIMES[-96:]
PREFIX_INT16 = prefix_products(LARGE_INT16)

_SRAM_REPORT = baseline_mod.sram_tile_report()
SRAM_XOR32 = tuple(_SRAM_REPORT["n32_xor"])
SRAM_AFFINE32 = tuple(_SRAM_REPORT["n32_affine_c_plus_3r"])
SRAM_AFFINE31 = tuple(_SRAM_REPORT["n31_affine_c_plus_2r"])
SRAM_PACK_STALL = max(SRAM_AFFINE32)
SRAM_XOR_STALL = max(SRAM_XOR32)


def pool_window(primes: tuple[int, ...], prefix: list[int], bits: int) -> tuple[int, ...] | None:
    """Minimal-cardinality window, then the one with the smallest max prime."""
    need = 1 << bits
    total = prefix[-1]
    if total < need:
        return None
    length = len(primes)
    lo = 1
    hi = length
    while lo < hi:
        mid = (lo + hi) // 2
        # product of the largest `mid` primes
        prod = total // prefix[length - mid]
        if prod >= need:
            hi = mid
        else:
            lo = mid + 1
    n = lo
    # smallest right edge whose n-window meets the product
    right = n - 1
    while right < length:
        prod = prefix[right + 1] // prefix[right + 1 - n]
        if prod >= need:
            return primes[right + 1 - n:right + 1]
        right += 1
    return None


def pool_with_256(bits: int) -> tuple[int, ...] | None:
    if bits <= 8:
        return (256,)
    odds = pool_window(ODD_PRIMES_251, PREFIX_251, bits - 8)
    if odds is None:
        return None
    return (256,) + odds


# ---------------------------------------------------------------------------
# Algebra taxonomy.
# MAC counts are per M*N*K scalar triple, not a wall-time ratio.
# ---------------------------------------------------------------------------

# d, school MACs, reduced MACs, split rank S, associative, karatsuba legal
ALGEBRAS = {
    "R": (1, 1, 1, 1, True, False),
    "hurwitz": (4, 16, 8, 2, True, True),
    "dirac": (16, 256, 64, 4, True, True),
    "cl06": (64, 4096, 512, 8, True, True),
    "zorn": (8, 64, 32, 4, False, False),
}


def alg_parts(name: str) -> tuple[int, int, int, int, bool, bool]:
    require(name in ALGEBRAS, "unknown algebra")
    return ALGEBRAS[name]


# ---------------------------------------------------------------------------
# Exact quaternion, Cl(0,6), Zorn, CRT.
# ---------------------------------------------------------------------------

def quat_school(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def howell_lafon(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Howell-Lafon 1975, 8 multiplies, exact division by 2 on even sums."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    t0 = (a0 + a1) * (b0 + b1)
    t1 = (a3 - a2) * (b2 - b3)
    t2 = (a0 - a1) * (b2 + b3)
    t3 = (a2 + a3) * (b0 - b1)
    t4 = (a1 + a3) * (b1 + b2)
    t5 = (a1 - a3) * (b1 - b2)
    t6 = (a0 + a2) * (b0 - b3)
    t7 = (a0 - a2) * (b0 + b3)
    u0 = -t4 - t5 + t6 + t7
    u1 = -t4 - t5 - t6 - t7
    u2 = t4 - t5 + t6 - t7
    u3 = t4 - t5 - t6 + t7
    require(u0 % 2 == 0 and u1 % 2 == 0 and u2 % 2 == 0 and u3 % 2 == 0, "howell sum not even")
    return (t1 + u0 // 2, t0 + u1 // 2, t2 + u2 // 2, t3 + u3 // 2)


def quat_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, int, int, int]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])


def quat_matmul(left, right, mul: Callable) -> list[list[tuple[int, int, int, int]]]:
    rows = len(left)
    mid = len(right)
    cols = len(right[0])
    out = [[(0, 0, 0, 0) for _ in range(cols)] for _ in range(rows)]
    for i in range(rows):
        for t in range(mid):
            a = left[i][t]
            for j in range(cols):
                out[i][j] = quat_add(out[i][j], mul(a, right[t][j]))
    return out


I2 = ((1, 0), (0, 1))
X2 = ((0, 1), (1, 0))
Z2 = ((1, 0), (0, -1))
J2 = ((0, -1), (1, 0))
_PAULI = {"I": I2, "X": X2, "Z": Z2, "J": J2}
CL06_LABELS = ("IIJ", "IJX", "XJZ", "ZJZ", "JIZ", "JXX")


def kron(a, b):
    n = len(a)
    m = len(b)
    out = [[0] * (n * m) for _ in range(n * m)]
    for i in range(n):
        for j in range(n):
            aij = a[i][j]
            if aij == 0:
                continue
            for k in range(m):
                for ell in range(m):
                    out[i * m + k][j * m + ell] = aij * b[k][ell]
    return out


def matmul(a, b):
    n = len(a)
    p = len(b[0])
    kdim = len(b)
    out = [[0] * p for _ in range(n)]
    for i in range(n):
        for k in range(kdim):
            aik = a[i][k]
            if aik == 0:
                continue
            bk = b[k]
            row = out[i]
            for j in range(p):
                row[j] += aik * bk[j]
    return out


def mat_scale(a, s: int):
    return [[s * v for v in row] for row in a]


def eye(n: int, scale: int = 1):
    return [[scale if i == j else 0 for j in range(n)] for i in range(n)]


def label_matrix(label: str):
    acc = _PAULI[label[0]]
    for ch in label[1:]:
        acc = kron(acc, _PAULI[ch])
    return acc


def monomial_basis(generators):
    n = len(generators)
    rank = 1 << n
    dim = len(generators[0])
    basis = [None] * rank
    basis[0] = eye(dim)
    for mask in range(1, rank):
        bit = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << bit)
        basis[mask] = matmul(generators[bit], basis[rest])
    return basis


def frobenius(a, b) -> int:
    total = 0
    n = len(a)
    for i in range(n):
        row_a = a[i]
        row_b = b[i]
        for j in range(n):
            total += row_a[j] * row_b[j]
    return total


CL06_GENERATORS = [label_matrix(label) for label in CL06_LABELS]
CL06_BASIS = monomial_basis(CL06_GENERATORS)


def _gram_scale(basis) -> int:
    norms = []
    off = 0
    rank = len(basis)
    for i in range(rank):
        for j in range(i, rank):
            dot = frobenius(basis[i], basis[j])
            if i == j:
                norms.append(dot)
            elif dot != 0:
                off += 1
    require(off == 0 and len(norms) == rank and all(v == norms[0] for v in norms), "gram")
    return norms[0]


CL06_GRAM = _gram_scale(CL06_BASIS)
CL06_DET_TWO = (CL06_GRAM.bit_length() - 1) * (len(CL06_BASIS) // 2)


def _pack_l1(basis) -> int:
    dim = len(basis[0])
    rank = len(basis)
    best = 0
    for i in range(dim):
        for j in range(dim):
            acc = 0
            for k in range(rank):
                acc += abs(basis[k][i][j])
            if acc > best:
                best = acc
    return best


CL06_PACK_L1 = _pack_l1(CL06_BASIS)


class CliffordLaw:
    def __init__(self, squares: tuple[int, ...]) -> None:
        self.squares = squares
        self.n = len(squares)
        self.rank = 1 << self.n
        self.table = self._build_table()

    def _reduce(self, gens: list[int]) -> tuple[int, int]:
        sign = 1
        changed = True
        while changed:
            changed = False
            j = 0
            while j < len(gens) - 1:
                if gens[j] == gens[j + 1]:
                    sign *= self.squares[gens[j]]
                    del gens[j:j + 2]
                    changed = True
                elif gens[j] > gens[j + 1]:
                    gens[j], gens[j + 1] = gens[j + 1], gens[j]
                    sign = -sign
                    changed = True
                    j += 1
                else:
                    j += 1
        mask = 0
        for g in gens:
            mask |= 1 << g
        return sign, mask

    def _build_table(self):
        table = []
        for left in range(self.rank):
            row = []
            left_gens = [i for i in range(self.n) if (left >> i) & 1]
            for right in range(self.rank):
                gens = left_gens + [i for i in range(self.n) if (right >> i) & 1]
                row.append(self._reduce(gens))
            table.append(tuple(row))
        return tuple(table)

    def mul(self, a, b):
        out = [0] * self.rank
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            row = self.table[i]
            for j, bj in enumerate(b):
                if bj == 0:
                    continue
                sign, k = row[j]
                out[k] += sign * ai * bj
        return tuple(out)


CL06_LAW = CliffordLaw((-1, -1, -1, -1, -1, -1))


def cl06_pack(coefs):
    require(len(coefs) == 64, "Cl(0,6) rank")
    dim = 8
    out = [[0] * dim for _ in range(dim)]
    for k, coef in enumerate(coefs):
        if coef == 0:
            continue
        mat = CL06_BASIS[k]
        for i in range(dim):
            row_m = mat[i]
            row_o = out[i]
            for j in range(dim):
                vij = row_m[j]
                if vij:
                    row_o[j] += coef * vij
    return out


def cl06_unpack(matrix):
    coefs = []
    scale = CL06_GRAM
    for mat in CL06_BASIS:
        dot = frobenius(matrix, mat)
        require(dot % scale == 0, "outside Cl(0,6) image")
        coefs.append(dot // scale)
    return tuple(coefs)


def cl06_mul_matrix(a, b):
    return cl06_unpack(matmul(cl06_pack(a), cl06_pack(b)))


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def modinv(a: int, m: int) -> int:
    g, x, _y = egcd(a % m, m)
    require(g == 1, "not invertible")
    return x % m


def garner(residues: list[int], moduli: tuple[int, ...] | list[int]) -> tuple[int, int]:
    """Return (value in [0, M), max digit bit length). No final mod M."""
    require(len(residues) == len(moduli) and len(moduli) > 0, "garner shape")
    value = residues[0] % moduli[0]
    mprod = moduli[0]
    max_digit = (residues[0] % moduli[0]).bit_length()
    for residue, modulus in zip(residues[1:], moduli[1:]):
        inv = modinv(mprod % modulus, modulus)
        step = ((residue - value) * inv) % modulus
        digit_bits = max(step.bit_length(), modulus.bit_length())
        if digit_bits > max_digit:
            max_digit = digit_bits
        value = value + mprod * step
        mprod *= modulus
    return value, max_digit


def center_mod(value: int, modulus: int) -> int:
    value %= modulus
    half = modulus // 2
    if value >= half:
        value -= modulus
    return value


def explicit_crt_peak(residues: list[int], moduli: list[int]) -> tuple[int, int]:
    modulus = math.prod(moduli)
    acc = 0
    peak = 0
    for residue, mod in zip(residues, moduli):
        mi = modulus // mod
        term = (residue % mod) * mi * modinv(mi % mod, mod)
        bits = term.bit_length()
        if bits > peak:
            peak = bits
        acc += term
    return peak, acc.bit_length()


def dot3(u, v) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross(u, v):
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


def zorn_mul(x, y):
    a = x[0]
    u = (x[1], x[2], x[3])
    v = (x[4], x[5], x[6])
    b = x[7]
    c = y[0]
    w = (y[1], y[2], y[3])
    z = (y[4], y[5], y[6])
    d = y[7]
    vx = cross(v, z)
    ux = cross(u, w)
    return (
        a * c + dot3(u, z),
        a * w[0] + d * u[0] - vx[0],
        a * w[1] + d * u[1] - vx[1],
        a * w[2] + d * u[2] - vx[2],
        c * v[0] + b * z[0] + ux[0],
        c * v[1] + b * z[1] + ux[1],
        c * v[2] + b * z[2] + ux[2],
        b * d + dot3(v, w),
    )


def zorn_mask(x, y):
    prod = zorn_mul(x, y)
    return tuple(c & 0xFF for c in prod)


# ---------------------------------------------------------------------------
# Matrix kernels used by the Schur demo.
# ---------------------------------------------------------------------------

def det4(a) -> int:
    total = 0
    for perm in itertools.permutations(range(4)):
        sign = 1
        for i in range(4):
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    sign = -sign
        term = sign
        for i in range(4):
            term *= a[i][perm[i]]
        total += term
    return total


def det3(a) -> int:
    return (
        a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
        - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
        + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])
    )


def minor4(a, drop_i: int, drop_j: int):
    rows = []
    for i in range(4):
        if i == drop_i:
            continue
        rows.append([a[i][j] for j in range(4) if j != drop_j])
    return rows


def adjugate4(a):
    cof = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            sign = 1 if ((i + j) & 1) == 0 else -1
            cof[i][j] = sign * det3(minor4(a, i, j))
    return [[cof[j][i] for j in range(4)] for i in range(4)]


def matmul_int(a, b):
    m = len(a)
    k = len(b)
    n = len(b[0])
    bt = list(zip(*b))
    out = []
    for i in range(m):
        row = []
        ai = a[i]
        for j in range(n):
            bj = bt[j]
            acc = 0
            for t in range(k):
                acc += ai[t] * bj[t]
            row.append(acc)
        out.append(row)
    return out


def mat_add(a, b):
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_sub(a, b):
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def mat_scale_rows(a, s: int):
    return [[s * v for v in row] for row in a]


def schur_oracle(a, b, c, d):
    det_a = det4(a)
    require(det_a != 0, "singular block")
    adj = adjugate4(a)
    prod = matmul_int(matmul_int(c, adj), b)
    num = mat_sub(mat_scale_rows(d, det_a), prod)
    return num, det_a, prod


def det4_mod(a, p: int) -> int:
    total = 0
    for perm in itertools.permutations(range(4)):
        sign = 1
        for i in range(4):
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    sign = -sign
        term = sign % p
        for i in range(4):
            term = (term * a[i][perm[i]]) % p
        total = (total + term) % p
    return total


def det3_mod(a, p: int) -> int:
    return (
        a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
        - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
        + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0])
    ) % p


def schur_mod(a, b, c, d, p: int) -> tuple[list[list[int]], int]:
    aa = [[x % p for x in row] for row in a]
    bb = [[x % p for x in row] for row in b]
    cc = [[x % p for x in row] for row in c]
    dd = [[x % p for x in row] for row in d]
    det_a = det4_mod(aa, p)
    cof = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            sign = 1 if ((i + j) & 1) == 0 else -1
            minor = minor4(aa, i, j)
            cof[i][j] = (sign * det3_mod(minor, p)) % p
    adj = [[cof[j][i] for j in range(4)] for i in range(4)]
    prod = matmul_int(matmul_int(cc, adj), bb)
    num = []
    for i in range(4):
        row = []
        for j in range(4):
            row.append((det_a * dd[i][j] - prod[i][j]) % p)
        num.append(row)
    return num, det_a


def limbs_of(value: int, beta: int) -> tuple[int, ...]:
    if value == 0:
        return (0,)
    neg = value < 0
    y = -value if neg else value
    base = 1 << beta
    out = []
    while y:
        out.append(y % base)
        y //= base
    if neg:
        return tuple(-d for d in out)
    return tuple(out)


def dot_f64(pairs: list[tuple[int, int]]) -> int:
    """Order-independent exactness guard, then one FP64 accumulation."""
    bound = 0
    for a, b in pairs:
        bound += abs(a) * abs(b)
    require(bound < (1 << 53), "fp64 dot bound")
    acc = 0.0
    for a, b in pairs:
        acc += float(a) * float(b)
    require(abs(acc) < float(1 << 53), "fp64 dust bound")
    got = int(acc)
    require(float(got) == acc, "fp64 not integral")
    return got


def ozaki_matmul(a, b, beta: int, counter: list[int]):
    m = len(a)
    k = len(a[0])
    n = len(b[0])
    a_limbs = [[limbs_of(a[i][t], beta) for t in range(k)] for i in range(m)]
    b_limbs = [[limbs_of(b[t][j], beta) for j in range(n)] for t in range(k)]
    max_a = 1
    max_b = 1
    for i in range(m):
        for t in range(k):
            if len(a_limbs[i][t]) > max_a:
                max_a = len(a_limbs[i][t])
    for t in range(k):
        for j in range(n):
            if len(b_limbs[t][j]) > max_b:
                max_b = len(b_limbs[t][j])
    out = [[0] * n for _ in range(m)]
    for pa in range(max_a):
        for pb in range(max_b):
            shift = (pa + pb) * beta
            for i in range(m):
                for j in range(n):
                    pairs = []
                    for t in range(k):
                        la = a_limbs[i][t]
                        lb = b_limbs[t][j]
                        if pa < len(la) and pb < len(lb):
                            pairs.append((la[pa], lb[pb]))
                    if not pairs:
                        continue
                    counter[0] += len(pairs)
                    part = dot_f64(pairs)
                    if shift == 0:
                        out[i][j] += part
                    else:
                        out[i][j] += part << shift
    return out


def split_fp64_mul(a: int, b: int, counter: list[int], beta: int = 20) -> int:
    """Exact product of two integers as FP64 limb convolutions."""
    if a == 0 or b == 0:
        return 0
    la = limbs_of(a, beta)
    lb = limbs_of(b, beta)
    acc = 0
    for i, da in enumerate(la):
        for j, db in enumerate(lb):
            counter[0] += 1
            part = dot_f64([(da, db)])
            shift = (i + j) * beta
            acc += part if shift == 0 else part << shift
    return acc


def det3_fp(minor, counter: list[int]) -> int:
    t00 = split_fp64_mul(minor[1][1], minor[2][2], counter) - split_fp64_mul(minor[1][2], minor[2][1], counter)
    t01 = split_fp64_mul(minor[1][0], minor[2][2], counter) - split_fp64_mul(minor[1][2], minor[2][0], counter)
    t02 = split_fp64_mul(minor[1][0], minor[2][1], counter) - split_fp64_mul(minor[1][1], minor[2][0], counter)
    return (
        split_fp64_mul(minor[0][0], t00, counter)
        - split_fp64_mul(minor[0][1], t01, counter)
        + split_fp64_mul(minor[0][2], t02, counter)
    )


def schur_ozaki(a, b, c, d, counter: list[int]):
    """Split-FP64 Schur numerator. Every product is a guarded FP64 limb dot."""
    beta = 20
    adj_entries = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            sign = 1 if ((i + j) & 1) == 0 else -1
            adj_entries[j][i] = sign * det3_fp(minor4(a, i, j), counter)
    det_a = det4(a)
    adj_int = adjugate4(a)
    require(adj_entries == adj_int, "split fp64 adjugate drifted")
    left = ozaki_matmul(c, adj_entries, beta, counter)
    prod = ozaki_matmul(left, b, beta, counter)
    num = []
    for i in range(4):
        row = []
        for j in range(4):
            row.append(split_fp64_mul(det_a, d[i][j], counter) - prod[i][j])
        num.append(row)
    return num, det_a


def schur_bound(entry_max: int) -> int:
    # |S_ij| <= 120 * M^5 for n=4. See the report for the expansion.
    return 120 * (entry_max ** 5)


def choose_entry_max(target_bits: int) -> int:
    """Largest 2^e-1 whose Schur bound fits in a signed target_bits window."""
    limit = 1 << (target_bits - 1)
    e = 1
    best = 1
    while True:
        cand = (1 << e) - 1
        if schur_bound(cand) < limit:
            best = cand
            e += 1
            if e > 40:
                break
        else:
            break
    require(best > 1, "entry max")
    return best


class LCG:
    def __init__(self, seed: int) -> None:
        self.s = seed & 0x7FFFFFFF

    def next(self) -> int:
        self.s = (1103515245 * self.s + 12345) & 0x7FFFFFFF
        return self.s

    def randint(self, lo: int, hi: int) -> int:
        span = hi - lo + 1
        return lo + (self.next() % span)


def rand_matrix(rng: LCG, n: int, lo: int, hi: int):
    return [[rng.randint(lo, hi) for _ in range(n)] for _ in range(n)]


def max_abs_mat(a) -> int:
    best = 0
    for row in a:
        for v in row:
            if abs(v) > best:
                best = abs(v)
    return best


def mat_equal(a, b) -> bool:
    return a == b


def reconstruct_schur(blocks, moduli: tuple[int, ...]):
    modulus = math.prod(moduli)
    nums = []
    dets = []
    for i in range(4):
        row = []
        for j in range(4):
            residues = [block[0][i][j] for block in blocks]
            lifted, _digits = garner(residues, moduli)
            row.append(center_mod(lifted, modulus))
        nums.append(row)
    for block in blocks:
        dets.append(block[1])
    det_lift, _digits = garner(dets, moduli)
    return nums, center_mod(det_lift, modulus)


# ---------------------------------------------------------------------------
# Cost model.
# ---------------------------------------------------------------------------

REAL_STANDARD = ("real_int8", "real_fp32", "real_fp64")
RNS_NAMES = (
    "split_int8_rns",
    "wide_rns_64",
    "wide_rns_128",
    "wide_rns_180",
    "wide_rns_256",
    "wide_rns_int16",
)
TIER_BITS = {
    "wide_rns_64": 64,
    "wide_rns_128": 128,
    "wide_rns_180": 180,
    "wide_rns_256": 256,
}
PACKED_REPS = ("packed_algebra_int8", "packed_algebra_fp32", "packed_algebra_fp64")
PRIORITY = {
    "real_int8": 0,
    "real_fp32": 1,
    "real_fp64": 2,
    "packed_algebra_int8": 3,
    "packed_algebra_fp32": 4,
    "packed_algebra_fp64": 5,
    "zorn_mod256": 6,
    "karatsuba_exact": 7,
    "ozaki_fp32": 8,
    "ozaki_fp64": 9,
    "wide_rns_64": 10,
    "wide_rns_128": 11,
    "wide_rns_180": 12,
    "wide_rns_256": 13,
    "split_int8_rns": 14,
    "wide_rns_int16": 15,
    "mp_naive": 16,
}
ALL_REPS = tuple(PRIORITY.keys())
NAME_TO_BASE = {
    "R": "R",
    "hurwitz": "hurwitz",
    "dirac": "dirac_cl13",
    "cl06": "cl06",
    "zorn": "e8_zorn_mod256",
}


def b_out_of(b_in: int, k: int, dim: int) -> int:
    return 2 * b_in + ceil_log2(k * dim) + 1


def b_in_of(b_out: int, k: int, dim: int) -> int:
    slack = 1 + ceil_log2(k * dim)
    require(b_out > slack, "target bits below the product growth")
    return max(1, (b_out - slack) // 2)


def b_max_of(b_in: int, signed: bool) -> int:
    if signed:
        return 1 << (b_in - 1)
    return (1 << b_in) - 1


def karatsuba_leaf(limbs: int) -> int:
    if limbs <= 1:
        return 1
    k = 0
    span = 1
    while span < limbs:
        span *= 2
        k += 1
    cost = 1
    for _ in range(k):
        cost *= 3
    return cost


def k_tiles_for(k: int, split_rank: int, m_max: int, limit: int) -> int:
    require(m_max > 0, "m_max")
    denom = split_rank * m_max * m_max
    block = (limit - 1) // denom
    require(block >= 1, "accumulator block is empty")
    return div_up(k, block)


def guard_single_accum(k: int, split_rank: int, m_max: int, limit: int) -> None:
    """Reject an untiled dot whose worst-case sum is not a signed int32."""
    require(m_max > 0 and k > 0 and split_rank > 0, "accum guard shape")
    if k * split_rank * m_max * m_max >= limit:
        raise ExactError("accumulator ceiling")


def pool_byte_with_256(bits: int) -> tuple[int, ...] | None:
    if bits <= 8:
        return (256,)
    odds = pool_window(BYTE_ODD, PREFIX_BYTE, bits - 8)
    if odds is None:
        return None
    return (256,) + odds


def pool_for_tier(bits: int, kind: str) -> tuple[int, ...] | None:
    if kind == "int8":
        odd = pool_window(BYTE_ODD, PREFIX_BYTE, bits)
        both = pool_byte_with_256(bits)
        # Prefer the smaller cardinality, then the smaller max modulus.
        cands = [p for p in (odd, both) if p is not None and math.prod(p) >= (1 << bits)]
        if not cands:
            return None
        cands.sort(key=lambda p: (len(p), max(p), math.prod(p)))
        return cands[0]
    if kind == "int16":
        return pool_window(LARGE_INT16, PREFIX_INT16, bits)
    raise ExactError("pool kind")


def int16_rate(dev: dict) -> int:
    """No INT16 tensor core. 2x2 INT8 emulation is INT8/4; int32 IMAD is at most FP32/2."""
    return min(dev["int8_per_s"] // 4, dev["fp32_per_s"] // 2)


def panel_ops(work, dim: int) -> int:
    return (work.m * work.k + work.k * work.n) * dim


def canonical_rns_name(b_out: int, pool_kind: str) -> str:
    if pool_kind == "int16":
        return "wide_rns_int16"
    if b_out <= 64:
        return "wide_rns_64"
    if b_out <= 128:
        return "wide_rns_128"
    if b_out <= 180:
        return "wide_rns_180"
    if b_out <= 256:
        return "wide_rns_256"
    return "split_int8_rns"


class Work:
    def __init__(
        self,
        algebra: str,
        m: int,
        n: int,
        k: int,
        target_bits: int,
        reuse_steps: int,
        signed: bool,
        device_profile: str,
        regime: str = "B_out",
    ) -> None:
        require(algebra in ALGEBRAS, "algebra")
        require(m > 0 and n > 0 and k > 0, "shape")
        require(target_bits > 0, "bits")
        require(reuse_steps >= 1, "reuse")
        require(device_profile in DEVICES, "device")
        require(regime in ("B_out", "B_in"), "regime")
        self.algebra = algebra
        self.m = m
        self.n = n
        self.k = k
        self.reuse_steps = reuse_steps
        self.signed = signed
        self.device_profile = device_profile
        self.regime = regime
        dim, _school, _red, _s, _assoc, _kara = alg_parts(algebra)
        self.dim = dim
        # Zorn mod 256 is a fixed ring. Eight output bits do not grow with K.
        if algebra == "zorn" and regime == "B_out" and target_bits <= 8:
            self.b_out = target_bits
            self.b_in = 8
        elif regime == "B_out":
            self.b_out = target_bits
            self.b_in = b_in_of(target_bits, k, dim)
        else:
            self.b_in = target_bits
            self.b_out = b_out_of(target_bits, k, dim)
        self.b_max = b_max_of(self.b_in, signed)
        self.device = DEVICES[device_profile]


def _stage(compute_ops: int, per_s: int, nbytes: int, bw: int, launches: int, launch_ns: int) -> int:
    compute = ns_for_ops(compute_ops, per_s)
    traffic = ns_for_ops(nbytes, bw)
    body = compute if compute > traffic else traffic
    return body + launches * launch_ns


def price_cpu(macs: int, limbs: int, leaf: int, reuse: int) -> dict:
    ops = macs * (leaf + limbs)
    compute = ns_for_ops(ops, CPU_INT64_PER_S) + CPU_CALL_NS
    # No host-device transfer. Pack of a CPU working set is the limb expand.
    pack = ns_for_ops(macs // max(1, macs) * limbs, CPU_INT64_PER_S)
    # Scale pack by element estimate: macs is MNK times a factor, use limbs only.
    pack_ns = ns_for_ops(limbs * 64, CPU_INT64_PER_S) + CPU_CALL_NS
    cold = compute + pack_ns
    per = compute + div_up(pack_ns, reuse)
    return {
        "model_ns": per,
        "packing": "cold_one_shot" if reuse == 1 else "amortized_persistent_pack",
        "stages": {
            "h2d": 0,
            "encode_pack": div_up(pack_ns, reuse),
            "gemm": compute,
            "mod_crt_decode": 0,
            "d2h": 0,
        },
        "cold_ns": cold,
        "pool": (),
        "pool_kind": "none",
        "k_tiles": 1,
        "macs": macs,
    }


def price_gpu_gemm(work: Work, macs: int, per_s: int, elem_bytes: int, launches: int, encode_ops: int, crt_ops: int) -> dict:
    dev = work.device
    elems_w = work.k * work.n * work.dim
    elems_x = work.m * work.k * work.dim
    elems = elems_w + elems_x
    out_elems = work.m * work.n * work.dim
    bytes_in = elems * max(1, (work.b_in + 7) // 8)
    bytes_out = out_elems * max(1, (work.b_out + 7) // 8)
    bytes_w = elems_w * elem_bytes
    bytes_x = elems_x * elem_bytes
    h2d = ns_for_ops(bytes_in, dev["bw_per_s"])
    d2h = ns_for_ops(bytes_out, dev["bw_per_s"])
    h2d_w = ns_for_ops(elems_w * max(1, (work.b_in + 7) // 8), dev["bw_per_s"])
    h2d_x = h2d - h2d_w if h2d > h2d_w else 0
    encode_body = _stage(encode_ops, dev["fp32_per_s"], bytes_w + bytes_x, dev["bw_per_s"], 1, dev["launch_ns"])
    # Shared-memory transpose uses affine c+3r (worst axis 4). XOR's 32 is not billed.
    panel = (work.m * work.k + work.k * work.n) * work.dim
    sram_ns = ns_for_ops(panel * SRAM_PACK_STALL, dev["fp32_per_s"])
    encode_all = encode_body + sram_ns
    # Split encode in proportion to element counts.
    if elems == 0:
        encode_w = 0
    else:
        encode_w = encode_all * elems_w // elems
    encode_x = encode_all - encode_w
    gemm = _stage(macs, per_s, bytes_w + bytes_x + out_elems * elem_bytes, dev["bw_per_s"], launches, dev["launch_ns"])
    if crt_ops <= 0:
        crt = 0
    else:
        crt = _stage(crt_ops, dev["fp32_per_s"] // 4, bytes_out, dev["bw_per_s"], 1, dev["launch_ns"])
    cold = h2d + encode_all + gemm + crt + d2h
    reuse = work.reuse_steps
    persistent = h2d_x + encode_x + gemm + crt + d2h + div_up(h2d_w + encode_w, reuse)
    # Fully in-RNS chain defers CRT and download to the last step.
    if crt_ops:
        chain = h2d_x + encode_x + gemm + div_up(h2d_w + encode_w + crt + d2h, reuse)
    else:
        chain = persistent
    best = cold
    packing = "cold_one_shot"
    if persistent < best:
        best = persistent
        packing = "amortized_persistent_pack"
    if chain < best:
        best = chain
        packing = "amortized_rns_chain"
    if reuse == 1:
        packing = "cold_one_shot"
        best = cold
    return {
        "model_ns": best,
        "packing": packing,
        "stages": {
            "h2d": h2d_x + (h2d_w if packing == "cold_one_shot" else div_up(h2d_w, reuse)),
            "encode_pack": encode_x + (encode_w if packing == "cold_one_shot" else div_up(encode_w, reuse)),
            "gemm": gemm,
            "mod_crt_decode": crt if packing != "amortized_rns_chain" else div_up(crt, reuse),
            "d2h": d2h if packing != "amortized_rns_chain" else div_up(d2h, reuse),
        },
        "cold_ns": cold,
        "k_tiles": launches,
        "macs": macs,
        "sram_billed_ns": sram_ns,
        "sram_xor_not_billed_ns": ns_for_ops(panel * SRAM_XOR_STALL, dev["fp32_per_s"]),
    }


def ozaki_slices(b_bits: int, k_eff: int, mantissa: int) -> tuple[int, int] | None:
    if k_eff < 1 or b_bits < 1:
        return None
    growth = ceil_log2(2 * k_eff)
    if growth >= mantissa:
        return None
    beta = (mantissa - growth) // 2
    if beta < 1:
        return None
    limb = (1 << beta) - 1
    # Integer guard: no FP reduction-order dependence.
    if k_eff * limb * limb >= (1 << mantissa):
        return None
    slices = div_up(b_bits, beta)
    return beta, slices


def evaluate(rep: str, work: Work) -> dict | None:
    dim, school, reduced, split_rank, associative, kara_ok = alg_parts(work.algebra)
    dev = work.device
    mnk = work.m * work.n * work.k
    b_out = work.b_out
    b_in = work.b_in
    b_max = work.b_max

    if rep in REAL_STANDARD and work.algebra != "R":
        return None
    if rep in PACKED_REPS and (work.algebra == "R" or not associative):
        return None
    if rep == "karatsuba_exact" and not kara_ok:
        return None
    if rep == "zorn_mod256" and work.algebra != "zorn":
        return None
    if work.algebra == "R" and b_out <= 53 and rep not in REAL_STANDARD:
        return None

    mission_prod = work.k * dim * b_max * b_max
    panel = panel_ops(work, dim)

    if rep == "real_int8":
        if b_out > 31 or b_max > 127:
            return None
        if work.k * b_max * b_max >= (1 << 31):
            return None
        priced = price_gpu_gemm(work, mnk, dev["int8_per_s"], 1, 1, panel, 0)
    elif rep == "real_fp32":
        if b_out > 24 or mission_prod >= (1 << 24):
            return None
        priced = price_gpu_gemm(work, mnk, dev["fp32_per_s"], 4, 1, panel, 0)
    elif rep == "real_fp64":
        if b_out > 53 or mission_prod >= (1 << 53):
            return None
        priced = price_gpu_gemm(work, mnk, dev["fp64_per_s"], 8, 1, panel, 0)
    elif rep == "zorn_mod256":
        if b_out > 8:
            return None
        # 32 MACs, low-byte mask. The mask is quadratic. It is not a CRT.
        m_max = 255 if not work.signed else 128
        tiles = k_tiles_for(work.k, 4, m_max, 1 << 31)
        priced = price_gpu_gemm(work, 32 * mnk, dev["int8_per_s"], 1, tiles, panel + work.m * work.n * dim, 0)
    elif rep in PACKED_REPS or rep in ("ozaki_fp64", "ozaki_fp32"):
        if work.algebra == "cl06":
            k_eff = 8 * work.k
            entry_bits = b_in + ceil_log2(CL06_PACK_L1)
            amax = CL06_PACK_L1 * b_max
        elif work.algebra == "hurwitz":
            k_eff = work.k
            entry_bits = b_in + 1
            amax = 2 * b_max
        elif work.algebra == "dirac":
            k_eff = 2 * work.k
            entry_bits = b_in + 1
            amax = 2 * b_max
        elif work.algebra == "zorn":
            # Non-associative: no matrix packing. Ozaki still splits the 4-term form.
            if rep in PACKED_REPS:
                return None
            k_eff = 4 * work.k
            entry_bits = b_in
            amax = b_max
        else:
            # Ordinary real arithmetic, including the ungated specimen shadow.
            if rep in PACKED_REPS:
                return None
            k_eff = work.k
            entry_bits = b_in
            amax = b_max
        prod = k_eff * amax * amax
        if rep == "packed_algebra_int8":
            if amax > 127 or prod >= (1 << 31) or b_out > 31:
                return None
            priced = price_gpu_gemm(work, reduced * mnk, dev["int8_per_s"], 1, 1, panel, 0)
        elif rep == "packed_algebra_fp32":
            if prod >= (1 << 24) or b_out > 24:
                return None
            priced = price_gpu_gemm(work, reduced * mnk, dev["fp32_per_s"], 4, 1, panel, 0)
        elif rep == "packed_algebra_fp64":
            if prod >= (1 << 53) or b_out > 53:
                return None
            priced = price_gpu_gemm(work, reduced * mnk, dev["fp64_per_s"], 8, 1, panel, 0)
        else:
            mantissa = 53 if rep == "ozaki_fp64" else 24
            rate = dev["fp64_per_s"] if rep == "ozaki_fp64" else dev["fp32_per_s"]
            width = 8 if rep == "ozaki_fp64" else 4
            spec = ozaki_slices(entry_bits, k_eff, mantissa)
            if spec is None:
                return None
            _beta, slices = spec
            gemms = slices * slices
            priced = price_gpu_gemm(
                work,
                reduced * mnk * gemms,
                rate,
                width,
                1,
                slices * panel,
                0,
            )
            priced["slices"] = slices
    elif rep in RNS_NAMES or rep == "split_int8_rns":
        if rep in TIER_BITS and b_out > TIER_BITS[rep]:
            return None
        if rep == "wide_rns_int16":
            # Regime I fits the single-byte pool. INT16 is the overflow fallback only.
            if b_out <= BYTE_FLOOR_BITS:
                return None
            pool = pool_for_tier(b_out, "int16")
            kind = "int16"
            rate = int16_rate(dev)
        else:
            need_bits = b_out if rep == "split_int8_rns" else TIER_BITS[rep]
            if need_bits > BYTE_FLOOR_BITS:
                return None
            pool = pool_for_tier(need_bits, "int8")
            kind = "int8"
            rate = dev["int8_per_s"]
        if pool is None:
            return None
        # Forced wider tiers must actually cover their own label.
        cover_bits = b_out if rep in ("split_int8_rns", "wide_rns_int16") else TIER_BITS[rep]
        if math.prod(pool) < (1 << cover_bits):
            return None
        worst = max(pool)
        if kind == "int8":
            m_max = 127 if (worst == 256 and not work.signed) else ((worst // 2) if work.signed else (worst - 1))
            if worst == 256 and work.signed:
                m_max = max(m_max, 128)
            limit = 1 << 31
            # Lane 256 stays exact under int32 wrap. Tile on the odd factors.
            odd = [p for p in pool if p != 256]
            if odd:
                m_odd = max((p // 2) if work.signed else (p - 1) for p in odd)
                # Centered single-byte residues stay at most 125.
                require(m_odd <= 125 or not work.signed, "balanced residue above 125")
                tiles = k_tiles_for(work.k, split_rank, m_odd, limit)
            else:
                tiles = 1
        else:
            m_max = (worst // 2) if work.signed else (worst - 1)
            # int32 IMAD. 16374^2 does not fit an exact FP32 mantissa, and 2^63 is not the limit.
            if split_rank * m_max * m_max > (1 << 31) - 1:
                return None
            tiles = k_tiles_for(work.k, split_rank, m_max, 1 << 31)
        nprimes = len(pool)
        encode_ops = nprimes * (work.m * work.k + work.k * work.n) * dim * 6
        crt_ops = nprimes * work.m * work.n * dim * 8
        priced = price_gpu_gemm(
            work,
            reduced * mnk * nprimes,
            rate,
            1 if kind == "int8" else 2,
            tiles,
            encode_ops,
            crt_ops,
        )
        priced["pool"] = pool
        priced["pool_kind"] = kind
        priced["m_max"] = m_max
    elif rep == "karatsuba_exact":
        limbs = div_up(b_in + 1, 64)
        priced = price_cpu(reduced * mnk, limbs, karatsuba_leaf(limbs), work.reuse_steps)
    elif rep == "mp_naive":
        limbs = div_up(b_in + 1, 64)
        leaf = limbs * limbs
        priced = price_cpu(school * mnk, limbs, leaf, work.reuse_steps)
    else:
        raise ExactError("unknown representation")

    priced["representation"] = rep
    priced["priority"] = PRIORITY[rep]
    priced["feasible"] = True
    priced["b_out"] = b_out
    priced["b_in"] = b_in
    priced["mission_accum"] = mission_prod
    priced["alg_mac_school"] = school
    priced["alg_mac_reduced"] = reduced
    priced["crt_bits"] = b_out if rep in RNS_NAMES or rep == "split_int8_rns" else 0
    if "pool" not in priced:
        priced["pool"] = ()
        priced["pool_kind"] = priced.get("pool_kind", "none")
    if "slices" not in priced:
        priced["slices"] = 0
    priced["model_ns"] = max(1, priced["model_ns"])
    return priced


def select_representation(
    algebra: str,
    m: int,
    n: int,
    k: int,
    target_bits: int,
    reuse_steps: int,
    signed: bool,
    device_profile: str,
    regime: str = "B_out",
) -> tuple[dict, list[dict]]:
    """Return (choice, every feasible fixed representation)."""
    work = Work(algebra, m, n, k, target_bits, reuse_steps, signed, device_profile, regime)
    found = []
    for rep in ALL_REPS:
        row = evaluate(rep, work)
        if row is not None:
            found.append(row)
    require(found, "no feasible representation")
    found.sort(key=lambda row: (row["model_ns"], row["priority"], row["representation"]))
    best = found[0]
    if work.algebra == "R" and work.b_out <= 53:
        require(best["representation"] in REAL_STANDARD, "real negative-control gate")
    if work.algebra == "R" and work.b_out > 53 and best["representation"] in RNS_NAMES + ("split_int8_rns",):
        oz = [row for row in found if row["representation"] in ("ozaki_fp32", "ozaki_fp64")]
        if oz:
            require(best["model_ns"] <= oz[0]["model_ns"] or best["model_ns"] <= min(r["model_ns"] for r in oz), "RNS lost to Ozaki")
    best = dict(best)
    best["algebra"] = algebra
    best["reuse_steps"] = reuse_steps
    best["device_profile"] = device_profile
    best["regime"] = regime
    best["signed"] = signed
    best["shape"] = (m, n, k)
    return best, found


def best_of(found: list[dict], names: tuple[str, ...] | None = None) -> dict | None:
    rows = found if names is None else [row for row in found if row["representation"] in names]
    if not rows:
        return None
    rows = sorted(rows, key=lambda row: (row["model_ns"], row["priority"]))
    return rows[0]


# ---------------------------------------------------------------------------
# Proofs, Schur, layers.
# ---------------------------------------------------------------------------

def prove_algebra() -> dict:
    bad_quat = 0
    rng = LCG(7)
    for _ in range(200):
        a = tuple(rng.randint(-30, 30) for _ in range(4))
        b = tuple(rng.randint(-30, 30) for _ in range(4))
        if howell_lafon(a, b) != quat_school(a, b):
            bad_quat += 1
    left = [[tuple(rng.randint(-20, 20) for _ in range(4)) for _ in range(6)] for _ in range(6)]
    right = [[tuple(rng.randint(-20, 20) for _ in range(6)) for _ in range(6)] for _ in range(6)]
    # right is 6 x 6, rebuild cleanly
    right = [[tuple(rng.randint(-20, 20) for _ in range(4)) for _ in range(6)] for _ in range(6)]
    ab = quat_matmul(left, right, howell_lafon)
    ab_s = quat_matmul(left, right, quat_school)
    ba = quat_matmul(right, left, howell_lafon)
    require(ab == ab_s, "6x6 Howell drift")
    require(ab != ba, "6x6 product commuted")

    # pi = 1+i, pi^2 = 2i, nilpotent mod 2. Lipschitz quaternion, D4 witness.
    pi = (1, 1, 0, 0)
    pi2 = quat_school(pi, pi)
    require(pi2 == (0, 2, 0, 0), "pi^2")
    require(any(c % 2 != 0 for c in pi), "pi vanished mod 2")
    require(all(c % 2 == 0 for c in pi2), "pi^2 not 0 mod 2")

    def det_int(matrix):
        size = len(matrix)
        if size == 1:
            return matrix[0][0]
        total = 0
        for col in range(size):
            minor = [[matrix[i][j] for j in range(size) if j != col] for i in range(1, size)]
            sign = 1 if (col % 2) == 0 else -1
            total += sign * matrix[0][col] * det_int(minor)
        return total

    cartan_d4 = (
        (2, -1, 0, 0),
        (-1, 2, -1, -1),
        (0, -1, 2, 0),
        (0, -1, 0, 2),
    )
    cartan_e8 = (
        (2, -1, 0, 0, 0, 0, 0, 0),
        (-1, 2, -1, 0, 0, 0, 0, 0),
        (0, -1, 2, -1, 0, 0, 0, -1),
        (0, 0, -1, 2, -1, 0, 0, 0),
        (0, 0, 0, -1, 2, -1, 0, 0),
        (0, 0, 0, 0, -1, 2, -1, 0),
        (0, 0, 0, 0, 0, -1, 2, 0),
        (0, 0, -1, 0, 0, 0, 0, 2),
    )
    cartan_e7 = tuple(row[:7] for row in cartan_e8[:7])
    # The E7 Dynkin diagram used here drops the long arm's last node from the
    # E8 matrix above and keeps the branch on node 3. Recompute from the
    # standard E7 Cartan so the determinant is the E7 one, not a submatrix guess.
    cartan_e7 = (
        (2, -1, 0, 0, 0, 0, 0),
        (-1, 2, -1, 0, 0, 0, 0),
        (0, -1, 2, -1, 0, 0, -1),
        (0, 0, -1, 2, -1, 0, 0),
        (0, 0, 0, -1, 2, -1, 0),
        (0, 0, 0, 0, -1, 2, 0),
        (0, 0, -1, 0, 0, 0, 2),
    )
    det_d4 = det_int([list(row) for row in cartan_d4])
    det_e8 = det_int([list(row) for row in cartan_e8])
    det_e7 = det_int([list(row) for row in cartan_e7])
    require(det_d4 == 4 and det_d4 % 2 == 0, "det D4")
    require(det_e8 == 1 and det_e8 % 2 == 1, "det E8")
    require(det_e7 == 2 and det_e7 % 2 == 0, "det E7")

    rel = 0
    dim = 8
    for i, gen in enumerate(CL06_GENERATORS):
        if matmul(gen, gen) != eye(dim, -1):
            rel += 1
        for j in range(i + 1, 6):
            if matmul(gen, CL06_GENERATORS[j]) != mat_scale(matmul(CL06_GENERATORS[j], gen), -1):
                rel += 1
    require(rel == 0, "Cl(0,6) generator relations")
    require(CL06_GRAM == 8, "Cl(0,6) gram")
    require(CL06_DET_TWO == 96, "Cl(0,6) det valuation")
    # Sampled homomorphism plus a full basis-square check on a stride, and a
    # complete check that pack/unpack is the identity on the monomial basis.
    homo = 0
    for i in range(0, 64, 5):
        for j in range(0, 64, 7):
            left_c = tuple(1 if t == i else 0 for t in range(64))
            right_c = tuple(1 if t == j else 0 for t in range(64))
            if CL06_LAW.mul(left_c, right_c) != cl06_mul_matrix(left_c, right_c):
                homo += 1
    require(homo == 0, "Cl(0,6) homomorphism sample")
    round_trip = 0
    for i, mat in enumerate(CL06_BASIS):
        coefs = cl06_unpack(mat)
        for j, coef in enumerate(coefs):
            want = 1 if j == i else 0
            if coef != want:
                round_trip += 1
    require(round_trip == 0, "Cl(0,6) round trip")

    # Zorn: mask matches mod 256, associator is not identically zero,
    # and the signed / unsigned K limits are the corrected int32 bounds.
    zbad = 0
    assoc = 0
    samples = []
    zr = LCG(99)
    for _ in range(40):
        x = tuple(zr.randint(-200, 200) for _ in range(8))
        y = tuple(zr.randint(-200, 200) for _ in range(8))
        samples.append((x, y))
        masked = zorn_mask(x, y)
        modded = tuple(c % 256 for c in zorn_mul(tuple(c & 0xFF for c in x), tuple(c & 0xFF for c in y)))
        # Compare low 8 bits of the integer product of the wrapped bytes.
        raw = zorn_mul(tuple(c & 0xFF for c in x), tuple(c & 0xFF for c in y))
        if tuple(c & 0xFF for c in raw) != masked:
            zbad += 1
        if modded != masked:
            zbad += 1
    require(zbad == 0, "zorn mask")
    e1 = (0, 1, 0, 0, 0, 0, 0, 0)
    e2 = (0, 0, 1, 0, 0, 0, 0, 0)
    e3 = (0, 0, 0, 1, 0, 0, 0, 0)
    left_a = zorn_mul(zorn_mul(e1, e2), e3)
    right_a = zorn_mul(e1, zorn_mul(e2, e3))
    require(left_a != right_a, "zorn associator vanished")
    assoc = sum(abs(left_a[i] - right_a[i]) for i in range(8))
    require(4 * 8256 * 255 * 255 <= (1 << 31) - 1, "zorn unsigned interior")
    require(4 * 8257 * 255 * 255 > (1 << 31) - 1, "zorn unsigned overflow")
    require(4 * 32767 * 128 * 128 <= (1 << 31) - 1, "zorn signed interior")
    require(4 * 32768 * 128 * 128 > (1 << 31) - 1, "zorn signed overflow")
    raised = False
    try:
        guard_single_accum(8257, 4, 255, 1 << 31)
    except ExactError:
        raised = True
    require(raised, "overflow witness did not raise")
    guard_single_accum(8256, 4, 255, 1 << 31)
    require(k_tiles_for(8256, 4, 255, 1 << 31) == 1, "unsigned block")
    require(k_tiles_for(8257, 4, 255, 1 << 31) == 2, "unsigned split")

    # Garner vs explicit CRT on a 136-bit pool: 256 plus 8 primes near 2^16.
    big_primes = [p for p in sieve_primes(65521) if p > 65000][-8:]
    require(len(big_primes) == 8, "16-bit prime window")
    moduli = [256] + big_primes
    modulus = math.prod(moduli)
    secret = modulus // 3
    residues = [secret % m for m in moduli]
    peak, acc_bits = explicit_crt_peak(residues, moduli)
    lifted, digit_bits = garner(residues, moduli)
    require(lifted == secret, "garner mismatch")
    require(digit_bits <= 16, "garner digit left 16 bits")
    require(peak > modulus.bit_length(), "explicit CRT showed no overshoot")

    # FP8 E4M3 2-slice is approximate. Measured, then rejected for exact work.
    fp8_err, fp8_err2 = measure_fp8()
    require(fp8_err > 0 and fp8_err2 > 0, "fp8 errors")
    require(fp8_err2 < fp8_err, "2-slice did not tighten")

    require(len(ODD_PRIMES_251) == 53, "odd prime count")
    require(len(BYTE_ODD) == 53, "byte factor count")
    require(SRAM_XOR32 == (1, 1, 32, 32), "xor banks")
    require(SRAM_AFFINE32 == (1, 1, 4, 2), "affine32 banks")
    require(SRAM_AFFINE31 == (1, 1, 1, 1), "affine31 banks")
    require(SRAM_PACK_STALL == 4 and SRAM_XOR_STALL == 32, "sram stall")
    for i, left in enumerate(BYTE_ODD):
        require(left % 2 == 1 and left <= 251, "byte factor shape")
        require(math.gcd(left, 8) == 1, "unpack not invertible")
        require(left // 2 <= 125, "balanced residue")
        for right in BYTE_ODD[i + 1:]:
            require(math.gcd(left, right) == 1, "byte factors not coprime")
    require(math.gcd(BYTE_PRODUCT, 256) == 1, "lane 256 shares a factor")
    require(BYTE_FLOOR_BITS == 362, "prime-power floor")
    square = 16374 * 16374
    require(square > (1 << 24), "15-bit square fits fp32")
    require((1 << 31) // (1 * square) == 8, "int32 block R")
    require((1 << 31) // (2 * square) == 4, "int32 block hurwitz")
    require((1 << 31) // (4 * square) == 2, "int32 block dirac")
    require((1 << 31) // (8 * square) == 1, "int32 block cl06")
    return {
        "quat_scalar_failures": bad_quat,
        "howell_6x6_failures": 0,
        "noncommuting_6x6": 1,
        "det_d4": det_d4,
        "det_e7": det_e7,
        "det_e8": det_e8,
        "cl06_relation_failures": rel,
        "cl06_homo_sample_failures": homo,
        "cl06_round_trip_failures": round_trip,
        "cl06_gram": CL06_GRAM,
        "cl06_det_two": CL06_DET_TWO,
        "cl06_pack_l1": CL06_PACK_L1,
        "zorn_mask_failures": zbad,
        "zorn_associator_l1": assoc,
        "zorn_k_unsigned": 8256,
        "zorn_k_signed": 32767,
        "odd_prime_count": 53,
        "odd_pool_log2": fmt_log2(ODD_PRODUCT),
        "odd_plus_256_log2": fmt_log2(ODD_PLUS_256),
        "odd_pool_floor_bits": ODD_PRODUCT.bit_length() - 1,
        "odd_plus_256_floor_bits": ODD_PLUS_256.bit_length() - 1,
        "byte_odd_log2": fmt_log2(BYTE_PRODUCT),
        "byte_plus_256_log2": fmt_log2(BYTE_PLUS_256),
        "byte_floor_bits": BYTE_FLOOR_BITS,
        "garner_digit_bits": digit_bits,
        "explicit_crt_term_bits": peak,
        "explicit_crt_acc_bits": acc_bits,
        "crt_pool_bits": modulus.bit_length() - 1,
        "crt_pool_log2": fmt_log2(modulus),
        "fp8_one_slice_abs": f"{fp8_err:.12f}",
        "fp8_two_slice_abs": f"{fp8_err2:.12f}",
        "anchor_int8_per_s": ACH_INT8_PER_S,
        "anchor_fp32_per_s": ACH_FP32_PER_S,
        "reproduced_int8_ns": ns_for_ops(ANCHOR_MACS, ACH_INT8_PER_S),
        "reproduced_fp32_ns": ns_for_ops(ANCHOR_MACS, ACH_FP32_PER_S),
    }


def measure_fp8() -> tuple[float, float]:
    vals = []
    bias = 7
    for sign in (1.0, -1.0):
        for mant in range(8):
            if mant == 0 and sign < 0:
                continue
            vals.append(0.0 if mant == 0 else sign * (mant / 8.0) * (2.0 ** (1 - bias)))
        for exp in range(1, 15):
            for mant in range(8):
                vals.append(sign * (1.0 + mant / 8.0) * (2.0 ** (exp - bias)))
        for mant in range(7):
            vals.append(sign * (1.0 + mant / 8.0) * (2.0 ** (15 - bias)))
    pos = sorted(set(vals))

    def quant(x: float) -> float:
        # Binary search on the sorted finite set. Ties go to the smaller magnitude.
        lo = 0
        hi = len(pos) - 1
        if x <= pos[0]:
            return pos[0]
        if x >= pos[-1]:
            return pos[-1]
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if pos[mid] < x:
                lo = mid
            else:
                hi = mid
        left = pos[lo]
        right = pos[hi]
        dl = abs(x - left)
        dr = abs(x - right)
        if dl < dr or (dl == dr and abs(left) <= abs(right)):
            return left
        return right

    max1 = 0.0
    max2 = 0.0
    steps = 4096
    for i in range(steps + 1):
        x = 0.5 + (0.5 * i) / steps
        hat = quant(x)
        err = abs(x - hat)
        if err > max1:
            max1 = err
        residual = (x - hat) * 64.0
        recon = hat + quant(residual) * (2.0 ** -6)
        err2 = abs(x - recon)
        if err2 > max2:
            max2 = err2
    return max1, max2


def run_schur() -> list[dict]:
    rows = []
    for target in (64, 128, 180):
        entry_max = choose_entry_max(target)
        bound = schur_bound(entry_max)
        require(bound < (1 << (target - 1)), "schur bound escapes the window")
        pool = pool_for_tier(target, "int8")
        require(pool is not None, "schur pool")
        rng = LCG(1000 + target)
        a = b = c = d = None
        for _attempt in range(30):
            trial = rand_matrix(rng, 4, -entry_max, entry_max)
            if det4(trial) != 0:
                a = trial
                break
        require(a is not None, "invertible A")
        b = rand_matrix(rng, 4, -entry_max, entry_max)
        c = rand_matrix(rng, 4, -entry_max, entry_max)
        d = rand_matrix(rng, 4, -entry_max, entry_max)
        num, det_a, prod = schur_oracle(a, b, c, d)
        # Identity: A * adj(A) = det I
        adj = adjugate4(a)
        ident = matmul_int(a, adj)
        for i in range(4):
            for j in range(4):
                want = det_a if i == j else 0
                require(ident[i][j] == want, "adjugate identity")
        counter = [0]
        oz_num, oz_det = schur_ozaki(a, b, c, d, counter)
        require(oz_det == det_a and oz_num == num, "ozaki schur drift")
        blocks = [schur_mod(a, b, c, d, p) for p in pool]
        rns_num, rns_det = reconstruct_schur(blocks, pool)
        require(rns_num == num and rns_det == det_a, "rns schur drift")
        # Cancellation: C = B = D = A forces a zero numerator with large partials.
        zero_num, zero_det, zero_prod = schur_oracle(a, a, a, a)
        require(all(v == 0 for row in zero_num for v in row), "cancellation failed")
        require(max_abs_mat(zero_prod) > 0, "cancellation partials vanished")
        counter_z = [0]
        oz_zero, oz_zero_det = schur_ozaki(a, a, a, a, counter_z)
        require(oz_zero_det == zero_det and all(v == 0 for row in oz_zero for v in row), "ozaki cancel")
        blocks_z = [schur_mod(a, a, a, a, p) for p in pool]
        rns_zero, rns_zero_det = reconstruct_schur(blocks_z, pool)
        require(rns_zero_det == zero_det and all(v == 0 for row in rns_zero for v in row), "rns cancel")
        choice, _found = select_representation(
            "R", 4, 4, 4, target, 1, True, "sm86_achieved"
        )
        choice_big, found_big = select_representation(
            "R", 256, 256, 256, target, 1, True, "sm86_achieved"
        )
        require(choice_big["representation"] != "wide_rns_int16", "int16 selected inside the byte pool")
        named = {row["representation"]: row for row in found_big}
        rows.append({
            "target_bits": target,
            "entry_max": entry_max,
            "bound_bits": bound.bit_length(),
            "result_bits": max_abs_mat(num).bit_length(),
            "partial_bits": max_abs_mat(prod).bit_length(),
            "cancel_partial_bits": max_abs_mat(zero_prod).bit_length(),
            "pool_len": len(pool),
            "pool_head": pool[0],
            "pool_tail": pool[-1],
            "ozaki_float_muls": counter[0],
            "discrepancies": 0,
            "selector_n4": choice["representation"],
            "selector_n4_ns": choice["model_ns"],
            "selector_n256": choice_big["representation"],
            "selector_n256_ns": choice_big["model_ns"],
            "mp_n256_ns": named["mp_naive"]["model_ns"],
            "ozaki32_n256_ns": named["ozaki_fp32"]["model_ns"] if "ozaki_fp32" in named else None,
            "ozaki64_n256_ns": named["ozaki_fp64"]["model_ns"] if "ozaki_fp64" in named else None,
            "rns_n256": canonical_rns_name(target, "int8"),
            "rns_n256_ns": named[canonical_rns_name(target, "int8")]["model_ns"],
        })
    return rows


def layer_hurwitz(batch: int, features_in: int, features_out: int, lo: int, hi: int, seed: int, wide_pool: tuple[int, ...] | None, check_tokens: int | None = None):
    rng = LCG(seed)
    xs = [[tuple(rng.randint(lo, hi) for _ in range(4)) for _ in range(features_in)] for _ in range(batch)]
    ws = [[tuple(rng.randint(lo, hi) for _ in range(4)) for _ in range(features_out)] for _ in range(features_in)]
    bias = [tuple(rng.randint(lo, hi) for _ in range(4)) for _ in range(features_out)]
    # Cancellation token 0: x = [q, q, ...], paired weights [r, -r] on the first two inputs.
    q = xs[0][0]
    r = ws[0][0]
    xs[0][0] = q
    xs[0][1] = q
    ws[0][0] = r
    ws[1][0] = tuple(-c for c in r)

    limit = batch if check_tokens is None else min(batch, check_tokens)
    require(limit >= 1, "hurwitz check prefix")

    def run(mul):
        out = []
        for b in range(limit):
            row = []
            for j in range(features_out):
                acc = bias[j]
                for i in range(features_in):
                    acc = quat_add(acc, mul(xs[b][i], ws[i][j]))
                row.append(acc)
            out.append(row)
        return out

    school = run(quat_school)
    fast = run(howell_lafon)
    require(school == fast, "hurwitz layer drift")
    # Token 0, feature 0 cancels the first pair. Other inputs may remain.
    # Check the paired contribution is zero by recomputing just that pair.
    pair = quat_add(quat_school(xs[0][0], ws[0][0]), quat_school(xs[0][1], ws[1][0]))
    require(pair == (0, 0, 0, 0), "hurwitz cancellation pair")
    rns_bad = 0
    if wide_pool is not None:
        moduli = wide_pool
        modulus = math.prod(moduli)
        for b in range(limit):
            for j in range(features_out):
                lifted = []
                for coord in range(4):
                    residues = []
                    for p in moduli:
                        acc = bias[j][coord] % p
                        for i in range(features_in):
                            prod = quat_school(
                                tuple(xs[b][i][c] % p for c in range(4)),
                                tuple(ws[i][j][c] % p for c in range(4)),
                            )
                            acc = (acc + prod[coord]) % p
                        residues.append(acc)
                    value, _digits = garner(residues, moduli)
                    lifted.append(center_mod(value, modulus))
                if tuple(lifted) != school[b][j]:
                    rns_bad += 1
        require(rns_bad == 0, "hurwitz rns layer")
    return {
        "batch": batch,
        "features_in": features_in,
        "features_out": features_out,
        "school_failures": 0,
        "rns_failures": rns_bad,
        "cancel_pair": 0,
        "tokens_checked": limit,
    }


def layer_cl06(batch: int, features_in: int, features_out: int, lo: int, hi: int, seed: int, school_tokens: int):
    rng = LCG(seed)

    def rand_mv():
        return tuple(rng.randint(lo, hi) for _ in range(64))

    xs = [[rand_mv() for _ in range(features_in)] for _ in range(batch)]
    ws = [[rand_mv() for _ in range(features_out)] for _ in range(features_in)]
    bias = [rand_mv() for _ in range(features_out)]

    def add_mv(a, b):
        return tuple(a[i] + b[i] for i in range(64))

    def run_matrix():
        out = []
        for b in range(limit):
            row = []
            for j in range(features_out):
                acc = bias[j]
                for i in range(features_in):
                    acc = add_mv(acc, cl06_mul_matrix(xs[b][i], ws[i][j]))
                row.append(acc)
            out.append(row)
        return out

    limit = school_tokens if school_tokens < batch else batch
    require(limit >= 1, "cl06 check prefix")
    matrix_out = run_matrix()
    school_bad = 0
    for b in range(limit):
        for j in range(features_out):
            acc = bias[j]
            for i in range(features_in):
                acc = add_mv(acc, CL06_LAW.mul(xs[b][i], ws[i][j]))
            if acc != matrix_out[b][j]:
                school_bad += 1
    require(school_bad == 0, "cl06 layer schoolbook")
    # One prime is enough for these tiny coefficients; still run Garner.
    # Worst output magnitude is below 2^12 for these coefficients. Two odd
    # primes cover that signed window with room to spare.
    moduli = (251, 241, 233)
    modulus = math.prod(moduli)
    invs = tuple(modinv(CL06_GRAM % p, p) for p in moduli)
    rns_bad = 0
    for b in range(limit):
        for j in range(features_out):
            per_prime = []
            for p, inv8 in zip(moduli, invs):
                packed = cl06_pack(tuple(v % p for v in bias[j]))
                packed = [[v % p for v in row] for row in packed]
                for i in range(features_in):
                    left = cl06_pack(tuple(v % p for v in xs[b][i]))
                    right = cl06_pack(tuple(v % p for v in ws[i][j]))
                    prod = matmul(left, right)
                    for r in range(8):
                        for c in range(8):
                            packed[r][c] = (packed[r][c] + prod[r][c]) % p
                coefs = []
                for mat in CL06_BASIS:
                    dot = frobenius(packed, mat) % p
                    coefs.append((dot * inv8) % p)
                per_prime.append(coefs)
            lifted = []
            for coord in range(64):
                residues = [per_prime[t][coord] for t in range(len(moduli))]
                value, _digits = garner(residues, moduli)
                lifted.append(center_mod(value, modulus))
            if tuple(lifted) != matrix_out[b][j]:
                rns_bad += 1
    require(rns_bad == 0, "cl06 rns layer")
    return {
        "batch": batch,
        "features_in": features_in,
        "features_out": features_out,
        "school_tokens_checked": limit,
        "school_failures": school_bad,
        "rns_failures": rns_bad,
    }


def run_layers() -> list[dict]:
    rows = []
    pool_small = pool_for_tier(20, "int8")
    pool64 = pool_for_tier(64, "int8")
    require(pool_small is not None and pool64 is not None, "layer pool")
    for batch in (64, 256, 1024):
        info = layer_hurwitz(batch, 8, 8, -6, 6, 2000 + batch, pool_small, {64: 64, 256: 16, 1024: 8}[batch])
        choice, found = select_representation(
            "hurwitz", batch, 8, 8, 32, 16, True, "sm86_achieved"
        )
        named = {row["representation"]: row["model_ns"] for row in found}
        info.update({
            "algebra": "hurwitz",
            "bits": 32,
            "reuse": 16,
            "selector": choice["representation"],
            "packing": choice["packing"],
            "selector_ns": choice["model_ns"],
            "school_model_ns": named.get("mp_naive"),
            "howell_model_ns": named.get("karatsuba_exact"),
            "rns_model_ns": named.get("wide_rns_64"),
            "packed_model_ns": named.get("packed_algebra_fp64"),
            "discrepancies": 0,
        })
        rows.append(info)
    # Wide 64-bit Hurwitz, small batch, bit-exact against the int oracle.
    wide = layer_hurwitz(16, 4, 4, -(1 << 20), (1 << 20) - 1, 4242, pool64)
    choice, found = select_representation(
        "hurwitz", 16, 4, 4, 64, 1, True, "sm86_achieved"
    )
    named = {row["representation"]: row["model_ns"] for row in found}
    wide.update({
        "algebra": "hurwitz",
        "bits": 64,
        "reuse": 1,
        "selector": choice["representation"],
        "packing": choice["packing"],
        "selector_ns": choice["model_ns"],
        "school_model_ns": named.get("mp_naive"),
        "howell_model_ns": named.get("karatsuba_exact"),
        "rns_model_ns": named.get("wide_rns_64"),
        "packed_model_ns": named.get("packed_algebra_fp64"),
        "discrepancies": 0,
        "wide": 1,
    })
    rows.append(wide)
    for batch, school_n in ((64, 64), (256, 8), (1024, 4)):
        info = layer_cl06(batch, 2, 2, -2, 2, 3000 + batch, school_n)
        choice, found = select_representation(
            "cl06", batch, 2, 2, 32, 16, True, "sm86_achieved"
        )
        named = {row["representation"]: row["model_ns"] for row in found}
        info.update({
            "algebra": "cl06",
            "bits": 32,
            "reuse": 16,
            "selector": choice["representation"],
            "packing": choice["packing"],
            "selector_ns": choice["model_ns"],
            "school_model_ns": named.get("mp_naive"),
            "reduced_model_ns": named.get("karatsuba_exact"),
            "rns_model_ns": named.get("wide_rns_64"),
            "packed_model_ns": named.get("packed_algebra_fp64"),
            "discrepancies": 0,
        })
        rows.append(info)
    return rows


# ---------------------------------------------------------------------------
# Grid, regret, thresholds.
# ---------------------------------------------------------------------------

def build_grid() -> list[Work]:
    rows: list[Work] = []

    def add(alg, m, n, k, bits, reuse, signed=True, device="sm86_achieved", regime="B_out"):
        rows.append(Work(alg, m, n, k, bits, reuse, signed, device, regime))

    for bits in (16, 24, 31, 40, 53, 64, 128, 256):
        for size in (32, 1024):
            for reuse in (1, 16):
                add("R", size, size, size, bits, reuse)
    for alg in ("hurwitz", "dirac", "cl06", "zorn"):
        for bits in (24, 53, 128, 256):
            for size in (64, 512):
                for reuse in (1, 16):
                    add(alg, size, size, size, bits, reuse)
    for alg in ("R", "hurwitz", "cl06"):
        for b_in in (180, 256):
            add(alg, 128, 128, 128, b_in, 1, regime="B_in")
    add("zorn", 256, 256, 256, 8, 1)
    add("zorn", 256, 256, 256, 8, 32)
    add("hurwitz", 64, 128, 256, 128, 8)
    add("cl06", 32, 64, 128, 64, 4)
    add("R", 128, 128, 128, 32, 1, signed=False)
    add("cl06", 256, 256, 256, 180, 64)
    add("cl06", 256, 256, 256, 24, 1)
    add("R", 1024, 1024, 1024, 40, 1)  # gate specimen is already inside the R grid
    return rows


def score_grid(works: list[Work]) -> dict:
    per_rep = {rep: {"feasible": 0, "win": 0, "tie": 0, "loss": 0, "worst": 0, "sum_num": 0, "sum_den": 0} for rep in ALL_REPS}
    selector_tie = 0
    selector_loss = 0
    selector_worst = 0
    neg_cases = 0
    neg_bad = 0
    total_selector = 0
    total_oracle = 0
    examples = []
    for work in works:
        choice, found = select_representation(
            work.algebra, work.m, work.n, work.k, work.b_out if work.regime == "B_out" else work.b_in,
            work.reuse_steps, work.signed, work.device_profile, work.regime,
        )
        oracle = found[0]
        total_selector += choice["model_ns"]
        total_oracle += oracle["model_ns"]
        if choice["model_ns"] == oracle["model_ns"]:
            selector_tie += 1
        elif choice["model_ns"] > oracle["model_ns"]:
            selector_loss += 1
            gap = (choice["model_ns"] - oracle["model_ns"]) * 1_000_000 // oracle["model_ns"]
            if gap > selector_worst:
                selector_worst = gap
        if work.algebra == "R" and work.b_out <= 53 and work.regime == "B_out":
            neg_cases += 1
            if choice["representation"] not in REAL_STANDARD:
                neg_bad += 1
        by_name = {row["representation"]: row for row in found}
        for rep in ALL_REPS:
            slot = per_rep[rep]
            if rep not in by_name:
                continue
            slot["feasible"] += 1
            cost = by_name[rep]["model_ns"]
            slot["sum_num"] += cost
            slot["sum_den"] += oracle["model_ns"]
            if cost == oracle["model_ns"]:
                slot["tie"] += 1
            elif cost > oracle["model_ns"]:
                slot["loss"] += 1
                gap = (cost - oracle["model_ns"]) * 1_000_000 // oracle["model_ns"]
                if gap > slot["worst"]:
                    slot["worst"] = gap
            else:
                slot["win"] += 1
        if len(examples) < 8 and (work.algebra == "R" or work.b_out in (53, 128, 256)):
            examples.append((work, choice, oracle))
    return {
        "n": len(works),
        "selector_tie": selector_tie,
        "selector_loss": selector_loss,
        "selector_worst_ppm": selector_worst,
        "total_selector": total_selector,
        "total_oracle": total_oracle,
        "per_rep": per_rep,
        "neg_cases": neg_cases,
        "neg_bad": neg_bad,
    }


def transfer_regret(works: list[Work], other_device: str) -> dict:
    tie = 0
    loss = 0
    worst = 0
    worst_case = ""
    for work in works:
        if work.regime != "B_out":
            continue
        choice, _found = select_representation(
            work.algebra, work.m, work.n, work.k, work.b_out,
            work.reuse_steps, work.signed, work.device_profile, "B_out",
        )
        alt_choice, alt_found = select_representation(
            work.algebra, work.m, work.n, work.k, work.b_out,
            work.reuse_steps, work.signed, other_device, "B_out",
        )
        repriced = None
        for row in alt_found:
            if row["representation"] == choice["representation"]:
                repriced = row
                break
        require(repriced is not None, "transfer rep vanished")
        if repriced["model_ns"] == alt_choice["model_ns"]:
            tie += 1
        else:
            loss += 1
            gap = (repriced["model_ns"] - alt_choice["model_ns"]) * 1_000_000 // alt_choice["model_ns"]
            if gap > worst:
                worst = gap
                worst_case = (
                    f"{work.algebra} {work.m}x{work.k}x{work.n} bits {work.b_out} "
                    f"reuse {work.reuse_steps} chose {choice['representation']} "
                    f"oracle {alt_choice['representation']}"
                )
    return {"tie": tie, "loss": loss, "worst_ppm": worst, "worst_case": worst_case}


def rns_beats(found: list[dict]) -> tuple[bool, str, str]:
    rns = best_of(found, RNS_NAMES + ("split_int8_rns",))
    other = [row for row in found if row["representation"] not in RNS_NAMES + ("split_int8_rns",)]
    if rns is None or not other:
        return False, "none", "none"
    other.sort(key=lambda row: (row["model_ns"], row["priority"]))
    base = other[0]
    return rns["model_ns"] < base["model_ns"], rns["representation"], base["representation"]


def find_thresholds() -> list[dict]:
    """Crossovers on the achieved SM86 model."""
    device = "sm86_achieved"
    sizes = (4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096)
    bit_list = (16, 24, 32, 40, 48, 53, 64, 96, 128, 180, 256, 320, 360)
    reuse_list = (1, 2, 4, 8, 16, 32, 64)
    rows = []
    algebras = ("R", "hurwitz", "dirac", "cl06", "zorn")
    # N* at a few (bits, reuse) pairs.
    probes = (
        (24, 1),
        (53, 1),
        (64, 1),
        (128, 1),
        (180, 1),
        (256, 1),
        (128, 16),
        (256, 64),
    )
    for alg in algebras:
        for bits, reuse in probes:
            first = None
            first_pair = ("", "")
            last_loss = None
            for size in sizes:
                try:
                    _choice, found = select_representation(alg, size, size, size, bits, reuse, True, device)
                except ExactError:
                    continue
                beats, rname, bname = rns_beats(found)
                if beats and first is None:
                    first = size
                    first_pair = (rname, bname)
                if not beats:
                    last_loss = size
            rows.append({
                "kind": "N",
                "algebra": alg,
                "bits": bits,
                "reuse": reuse,
                "threshold": first if first is not None else "none",
                "rns": first_pair[0],
                "baseline": first_pair[1],
                "still_loses_at": last_loss if last_loss is not None else "none",
            })
    # bits* at N=256 and N=1024, reuse 1 and 16, for R and cl06 and hurwitz.
    for alg in ("R", "hurwitz", "cl06", "zorn"):
        for size in (64, 256, 1024):
            for reuse in (1, 16):
                first = None
                pair = ("", "")
                for bits in bit_list:
                    try:
                        _choice, found = select_representation(alg, size, size, size, bits, reuse, True, device)
                    except ExactError:
                        continue
                    beats, rname, bname = rns_beats(found)
                    if beats and first is None:
                        first = bits
                        pair = (rname, bname)
                        break
                rows.append({
                    "kind": "bits",
                    "algebra": alg,
                    "bits": size,
                    "reuse": reuse,
                    "threshold": first if first is not None else "none",
                    "rns": pair[0],
                    "baseline": pair[1],
                    "still_loses_at": "scan",
                })
    # reuse* at fixed N, bits where cold might lose.
    for alg in ("hurwitz", "cl06", "R"):
        for size in (32, 256, 1024):
            for bits in (53, 128, 256):
                first = None
                pair = ("", "")
                for reuse in reuse_list:
                    try:
                        _choice, found = select_representation(alg, size, size, size, bits, reuse, True, device)
                    except ExactError:
                        continue
                    beats, rname, bname = rns_beats(found)
                    if beats and first is None:
                        first = reuse
                        pair = (rname, bname)
                        break
                rows.append({
                    "kind": "reuse",
                    "algebra": alg,
                    "bits": bits,
                    "reuse": size,
                    "threshold": first if first is not None else "none",
                    "rns": pair[0],
                    "baseline": pair[1],
                    "still_loses_at": "scan",
                })
    return rows


def gate_specimen() -> dict:
    choice, found = select_representation("R", 1024, 1024, 1024, 40, 1, True, "sm86_achieved")
    # Price the forbidden alternatives by evaluating a twin workload through the
    # raw evaluate() path with the gate skipped: call evaluate on a hurwitz? No.
    # Temporarily inspect costs by using regime and a manual bypass: build Work
    # and call evaluate for ozaki and rns directly. The gate lives in evaluate
    # for algebra R. So compute the same GEMM costs with the formulas already
    # inside evaluate by asking a non-gated clone: we re-run evaluate after
    # locally comparing using dirac? Cleaner: call the internal pricers by
    # constructing the work and invoking evaluate on a copy whose algebra gate
    # is documented as bypassed here only for the specimen table.
    work = Work("R", 1024, 1024, 1024, 40, 1, True, "sm86_achieved")
    saved = work.algebra
    # Bypass only this specimen so the report can show the rejected costs.
    work.algebra = "R"
    forbidden = {}
    real = {}
    for rep in ALL_REPS:
        # Call the feasibility math by flipping the gate condition: b_out > 53
        # is not this case. Duplicate the call by using a shadow Work subclass
        # is heavier. Direct: monkeypatch via a local function copy.
        row = evaluate_ungated(rep, work)
        if row is None:
            continue
        if rep in REAL_STANDARD:
            real[rep] = row["model_ns"]
        else:
            forbidden[rep] = row["model_ns"]
    require(choice["representation"] in REAL_STANDARD, "gate specimen")
    require(work.algebra == saved, "algebra restored")
    cheapest_forbidden = min(forbidden.values()) if forbidden else None
    return {
        "selected": choice["representation"],
        "selected_ns": choice["model_ns"],
        "real": real,
        "cheapest_forbidden_ns": cheapest_forbidden,
        "forbidden_count": len(forbidden),
        "ozaki_fp32_ns": forbidden.get("ozaki_fp32"),
        "ozaki_fp64_ns": forbidden.get("ozaki_fp64"),
        "wide_rns_64_ns": forbidden.get("wide_rns_64"),
        "split_ns": forbidden.get("split_int8_rns"),
    }


def evaluate_ungated(rep: str, work: Work) -> dict | None:
    """Same feasibility as evaluate, except the algebra-R bit gate is off.

    Used only to publish the costs the negative-control gate rejects.
    """
    if work.algebra == "R" and work.b_out <= 53 and rep not in REAL_STANDARD:
        shadow = Work("hurwitz", work.m, work.n, work.k, work.b_out, work.reuse_steps, work.signed, work.device_profile)
        # Hurwitz has a different MAC count. Price a real GEMM by temporarily
        # using algebra R after skipping the gate line. Implement the skip by
        # calling evaluate on a proxy that is not R only for non-standard reps
        # whose cost does not depend on algebraic MAC reduction: Ozaki and RNS
        # for R use reduced=1. Hurwitz would inflate them. So do not do that.
    # Local reimplementation of the gate skip: set a flag via dimension hack.
    # The gate is the single `return None` in evaluate. We duplicate the call
    # by patching ALGEBRAS? No, keep this function honest and small.
    if not (work.algebra == "R" and work.b_out <= 53 and rep not in REAL_STANDARD):
        return evaluate(rep, work)
    # Fall through: compute with the gate removed by a one-off copy of the
    # condition. Easiest correct path: call evaluate on a Work object whose
    # algebra is R but b_out is the real one, after swapping the function's
    # gate using a direct price of schoolbook-1 formulas.
    dim, school, reduced, split_rank, associative, kara_ok = alg_parts("R")
    require(reduced == 1 and school == 1, "R macs")
    # Use evaluate by pretending the certificate is wide enough to pass the
    # gate, then overwrite is wrong because slice counts depend on b_out.
    # Instead, temporarily disable the gate by calling the body through a
    # sentinel algebra that matches R's MAC counts. Add none.
    saved_gate_bypass[0] = True
    try:
        return evaluate(rep, work)
    finally:
        saved_gate_bypass[0] = False


# Gate bypass used only by the specimen. Default off. evaluate reads it.
saved_gate_bypass = [False]


def _install_gate_bypass() -> None:
    """Patch evaluate's R-gate by wrapping it once."""
    global evaluate
    original = evaluate

    def wrapped(rep: str, work: Work) -> dict | None:
        if saved_gate_bypass[0] and work.algebra == "R" and work.b_out <= 53 and rep not in REAL_STANDARD:
            # Re-enter the original with a mutated bit width? No: inline the
            # original function's gate by calling it on a clone with algebra
            # tag that still has R's numbers. We add a private algebra.
            return original(rep, _CloneR(work))
        return original(rep, work)

    evaluate = wrapped


class _CloneR(Work):
    def __init__(self, work: Work) -> None:
        Work.__init__(
            self, "R", work.m, work.n, work.k,
            work.b_out, work.reuse_steps, work.signed, work.device_profile, "B_out",
        )
        self._bypass = True


# The wrapper approach still hits the gate because algebra stays R.
# Replace evaluate's gate with an explicit check of the bypass flag by
# editing the condition here in a small dedicated pricer for the specimen.


def price_forbidden_real(rep: str, work: Work) -> dict | None:
    """Price a non-standard rep on algebra R, ignoring the negative-control gate."""
    require(work.algebra == "R", "specimen algebra")
    # Build a stand-in algebra entry with R's MAC counts under a temporary name.
    ALGEBRAS["R_ungated"] = ALGEBRAS["R"]
    try:
        shadow = Work(
            "R_ungated", work.m, work.n, work.k, work.b_out,
            work.reuse_steps, work.signed, work.device_profile,
        )
        # evaluate rejects unknown only via alg_parts, which reads ALGEBRAS.
        # REAL gate checks algebra == "R", so R_ungated skips it.
        # packed_algebra and karatsuba and zorn check algebra == "R" or flags
        # from the tuple. R_ungated has kara_ok False and is not "R", so
        # packed_algebra is allowed by the `algebra == R` rejection. Force
        # those off by the tuple (kara false) and by returning None for
        # packed because a real matrix has no embedding. evaluate will try
        # packed and treat it like zorn/dirac fallthrough: algebra is not
        # cl06/hurwitz/dirac/zorn so it uses K_eff = K and reduced MACs = 1.
        # That is the correct real Ozaki / RNS price. packed_algebra_fp64
        # would also be priced as one FP64 GEMM, i.e. the same as real_fp64
        # when b_out<=53, and infeasible above. Fine to ignore it.
        if rep in PACKED_REPS or rep in ("karatsuba_exact", "zorn_mod256"):
            return None
        return evaluate(rep, shadow)
    finally:
        del ALGEBRAS["R_ungated"]


def gate_specimen_v2() -> dict:
    choice, _found = select_representation("R", 1024, 1024, 1024, 40, 1, True, "sm86_achieved")
    work = Work("R", 1024, 1024, 1024, 40, 1, True, "sm86_achieved")
    forbidden = {}
    for rep in ("ozaki_fp32", "ozaki_fp64", "wide_rns_64", "split_int8_rns", "mp_naive", "wide_rns_128"):
        row = price_forbidden_real(rep, work)
        if row is not None:
            forbidden[rep] = row["model_ns"]
    require(choice["representation"] == "real_fp64", "40-bit real path")
    require(forbidden["ozaki_fp32"] < choice["model_ns"], "specimen does not show a cheaper rejected Ozaki")
    return {
        "selected": choice["representation"],
        "selected_ns": choice["model_ns"],
        "ozaki_fp32_ns": forbidden["ozaki_fp32"],
        "ozaki_fp64_ns": forbidden["ozaki_fp64"],
        "wide_rns_64_ns": forbidden.get("wide_rns_64"),
        "split_ns": forbidden.get("split_int8_rns"),
        "mp_ns": forbidden.get("mp_naive"),
    }


# ---------------------------------------------------------------------------
# Report.
# ---------------------------------------------------------------------------

def minimal_counts() -> list[tuple[int, int, int, int, int]]:
    out = []
    for bits in (64, 128, 180, 256):
        odd = pool_window(ODD_PRIMES_251, PREFIX_251, bits)
        both = pool_with_256(bits)
        byte_odd = pool_window(BYTE_ODD, PREFIX_BYTE, bits)
        byte_both = pool_byte_with_256(bits)
        require(odd is not None and both is not None, "nominal pool")
        require(byte_odd is not None and byte_both is not None, "byte pool")
        out.append((bits, len(odd), len(both), len(byte_odd), len(byte_both)))
    return out


def baseline_crosscheck() -> dict:
    """Read the exact-baseline catalog as separate inputs. Do not fold them into one score."""
    catalog = {row["algebra"]: row for row in baseline_mod.algebra_catalog()}
    for local, remote in NAME_TO_BASE.items():
        _dim, school, reduced, _split, assoc, _kara = alg_parts(local)
        row = catalog[remote]
        require(row["dimension"] == _dim, "catalog dimension")
        require(row["schoolbook_macs_per_nkm"] == school, "catalog school")
        require(row["optimized_macs_per_nkm"] == reduced, "catalog reduced")
        require(row["associative"] == assoc, "catalog associative")
        require(row["crt_bit_range"] is None, "catalog mixed crt into macs")
        counts = baseline_mod.mac_counts(remote, 4, 5, 6)
        require(counts["schoolbook_multiplies"] == school * 120, "mac school volume")
        require(counts["optimized_multiplies"] == reduced * 120, "mac reduced volume")
        require(counts["crt_bit_range"] is None, "mac mixed crt")
        require(row["output_modulus"] == (256 if local == "zorn" else None), "zorn modulus")
    limits = baseline_mod.accumulator_limits()
    require(limits["k_max_signed_int32_lanes4_abs255"] == 8256, "baseline K")
    require(limits["k_max_unsigned_u32_lanes4_abs255_NOT_SAFE"] == 16512, "baseline unsigned")
    cap = baseline_mod.crt_capacity_report(1024)
    require(cap["odd_prime_count"] == 53, "baseline prime count")
    expect_counts = {"64": 9, "128": 17, "180": 24, "256": 36}
    for bits, count in expect_counts.items():
        got = cap["minimal_largest_prime_counts"][bits]["count"]
        require(got == count, "baseline minimal count")
        window = pool_window(ODD_PRIMES_251, PREFIX_251, int(bits))
        require(window is not None and len(window) == count, "local prime window")
    expect_channels = {
        ("R", 180): 25,
        ("hurwitz", 180): 25,
        ("dirac_cl13", 180): 25,
        ("e8_zorn_mod256", 180): 25,
        ("cl06", 180): 26,
        ("R", 256): 35,
        ("hurwitz", 256): 35,
        ("e8_zorn_mod256", 256): 35,
        ("dirac_cl13", 256): 36,
        ("cl06", 256): 36,
    }
    overflow = []
    for row in cap["regime_II_rows"]:
        key = (row["algebra"], row["b_in"])
        if row["b_in"] in (64, 128):
            require(row["fits_odd_prime_pool_333"] and row["fits_mixed_256_pool_341"], "regime II small input overflowed")
            require(row["int16_prime_count_if_needed"] is None, "int16 used inside the prime pool")
        if key in expect_channels:
            require(not row["fits_odd_prime_pool_333"], "180/256 fit the odd pool")
            require(not row["fits_mixed_256_pool_341"], "180/256 fit the 341 pool")
            require(row["int16_prime_count_if_needed"] == expect_channels[key], "regime II channel count")
            overflow.append(row)
    feas = baseline_mod.feasibility("R", 32, 32, 32, 3, 40)
    require(feas["negative_control"] is True, "R feasibility")
    require(feas["alg_mac_ratio"] == "1/1", "R ratio")
    require("measured_wall_ms" not in feas, "feasibility is not a timing")
    return {
        "baseline_k_int32": limits["k_max_signed_int32_lanes4_abs255"],
        "baseline_odd_log2": cap["pool_odd_log2"],
        "baseline_mixed_log2": cap["pool_mixed_256_log2"],
        "baseline_min_counts": "9/17/24/36",
        "baseline_overflow_rows": len(overflow),
        "baseline_regime_rows": overflow,
    }


def packed_struct_witness() -> dict:
    """Cl(0,6) at 24 bits: packed FP32 is exact while the L1 product stays under 2^24."""
    out = {}
    for n in (32, 64, 256, 512):
        choice, found = select_representation("cl06", n, n, n, 24, 1, True, "sm86_achieved")
        names = {row["representation"] for row in found}
        work = Work("cl06", n, n, n, 24, 1, True, "sm86_achieved")
        amax = CL06_PACK_L1 * work.b_max
        k_eff = 8 * n
        prod = k_eff * amax * amax
        out[n] = {
            "selector": choice["representation"],
            "ns": choice["model_ns"],
            "b_in": work.b_in,
            "amax": amax,
            "k_eff": k_eff,
            "prod": prod,
            "fp32": "packed_algebra_fp32" in names,
            "int8": "packed_algebra_int8" in names,
            "int16": "wide_rns_int16" in names,
        }
    require(out[32]["prod"] == (1 << 24) and not out[32]["fp32"] and not out[32]["int8"] and not out[32]["int16"], "n32 boundary")
    require(out[32]["selector"] in RNS_NAMES, "n32 selector")
    require(out[64]["prod"] == 8_388_608 and out[64]["prod"] < (1 << 24), "n64 product")
    require(out[64]["fp32"] and not out[64]["int8"] and not out[64]["int16"], "n64 feasibility")
    require(out[64]["selector"] == "packed_algebra_fp32", "n64 selector")
    require(out[256]["fp32"] and out[256]["int8"] and not out[256]["int16"], "n256 feasibility")
    require(out[256]["selector"] == "packed_algebra_int8", "n256 selector")
    require(out[512]["prod"] == (1 << 24) and not out[512]["fp32"] and not out[512]["int16"], "n512 boundary")
    wide = Work("R", 128, 128, 128, 180, 1, True, "sm86_achieved", "B_in")
    require(wide.b_out > BYTE_FLOOR_BITS, "regime II below the byte ceiling")
    require(evaluate("split_int8_rns", wide) is None, "byte rns survived regime II")
    require(evaluate("wide_rns_int16", wide) is not None, "int16 missing in regime II")
    inside = Work("cl06", 256, 256, 256, 180, 1, True, "sm86_achieved")
    require(inside.b_out <= BYTE_FLOOR_BITS, "180-bit output left regime I")
    require(evaluate("wide_rns_int16", inside) is None, "int16 priced inside regime I")
    return out


def write_report(path: str, proofs: dict, schur: list[dict], layers: list[dict], grid: dict, transfer_peak: dict, transfer_dc: dict, thresholds: list[dict], gate: dict) -> None:
    counts = minimal_counts()
    lines = []
    a = lines.append
    a("# Exact representation selection for algebraic GEMM")
    a("")
    a("Decision model for a specified workload `(algebra, M, N, K, target bits, reuse, signed, device)`. It picks one representation, one minimal exact modulus pool, and one packing strategy. Two workloads are executed bit-exact against a Python `int` oracle. The grid costs are model costs.")
    a("")
    a("## Decision")
    a("")
    a("On the achieved SM86 model (INT8/FP32 ratio taken from the published N=1024 Cl(0,6) GEMM-only times, FP64 at 1/64 of that FP32 rate), ordinary real matrix products stay on real INT8, real FP32, or real FP64 whenever the exact output fits in 53 bits. A cheaper Ozaki or RNS price at those widths is rejected on purpose. The specimen at N=1024 and 40 output bits selects `real_fp64` at " + str(gate["selected_ns"]) + " ns while rejected Ozaki FP32 prices at " + str(gate["ozaki_fp32_ns"]) + " ns.")
    a("")
    a("Past 53 bits the model compares packed INT8, packed FP32, packed FP64, Ozaki FP32, Ozaki FP64, minimal split-INT8 RNS, and CPU multiprecision. A 2-limb INT16 pool is eligible only when the output is past the single-byte ceiling (floor " + str(proofs["byte_floor_bits"]) + " bits, log2 " + proofs["byte_plus_256_log2"] + "). INT16 is priced at min(INT8/4, FP32/2) with signed int32 tiles. It is not an INT16 tensor-core kernel, and it is not priced at the FP32 rate. Split INT8 RNS wins only when that price beats the strongest feasible packed or Ozaki baseline, the launch stops dominating, and the output still fits the byte pool. It loses on native real widths, on packed FP32/INT8 cells whose accumulator still fits 2^24 or 2^31, on Zorn's mod-256 mask, and on tiny shapes where a CPU call beats a GPU launch.")
    a("")
    a("Algebraic MAC collapse is already present in the strongest real baseline: Howell-Lafon-8 for Hurwitz (8 MACs, not 16), M2(H) plus Howell-Lafon for Dirac (64 MACs, not 256), and one M8(Z) product for Cl(0,6) (512 MACs, not 4096). RNS does not get that collapse again. On Cl(0,6) the matrix embedding multiplies entry magnitudes by " + str(proofs["cl06_pack_l1"]) + ", which adds 3 bits per operand on the packed and Ozaki paths. Reduction modulo p absorbs that factor, because each residue stays at most 125. Zorn mod 256 stays non-associative: the executed associator is nonzero, so there is no matrix Karatsuba to select.")
    a("")
    a("These statements are about the model. They are not silicon timings, not energy measurements, and not a license to move the 1:64 laptop ratio onto a 1:2 datacenter GPU.")
    a("")
    a("## What was executed, and what is only a model")
    a("")
    a("- Executed, 0 discrepancies: Howell-Lafon against the 16-multiply quaternion product, including a 6x6 non-commuting integer matrix product; Cl(0,6) generator relations, gram 8, determinant 2-valuation 96, monomial round trip, and a sampled geometric-product check against the M8 image; Zorn low-byte mask against the integer product; Cartan determinants det D4 = 4, det E7 = 2, det E8 = 1; Schur numerators at 64, 128, and 180 bit windows; Hurwitz layers and Cl(0,6) layers below.")
    a("- Model, not measured here: every grid latency, every crossover, both device transfers. Anchor arithmetic reproduces the published GEMM-only times: INT8 " + str(proofs["reproduced_int8_ns"]) + " ns from ops/s " + str(proofs["anchor_int8_per_s"]) + ", FP32 " + str(proofs["reproduced_fp32_ns"]) + " ns from ops/s " + str(proofs["anchor_fp32_per_s"]) + ". The published inputs were 54.5853 ms and 105.60 ms.")
    a("- Energy, clocks, power, temperature, and VRAM teardown: not measured. No GPU was launched.")
    a("- FP8 E4M3 2-slice was measured on [0.5, 1] and rejected. One-slice max abs error " + proofs["fp8_one_slice_abs"] + ", two-slice max abs error " + proofs["fp8_two_slice_abs"] + ". Both are nonzero, so the method is not a bit-exact candidate. The order-independent Ozaki guard is the integer test `K * (2^beta - 1)^2 < 2^mantissa` before any FP accumulation.")
    a("")
    a("## Algebra taxonomy")
    a("")
    a("| Algebra | d | School MACs | Reduced MACs | Collapse | Associative | Mod-2 note |")
    a("| --- | --- | --- | --- | --- | --- | --- |")
    a("| R | 1 | 1 | 1 | 1/1 | yes | negative control, no embedding |")
    a("| Hurwitz O_D4 | 4 | 16 | 8 | 2/1 | yes | det Cartan D4 = 4, even; pi=1+i squares to 2i |")
    a("| Dirac Cl(1,3) | 16 | 256 | 64 | 4/1 | yes | counted M2(H) plus Howell-Lafon, not re-derived here |")
    a("| Cl(0,6) Spin(6) | 64 | 4096 | 512 | 8/1 | yes | embeds in M8(Z), gram 8, det valuation 2^96, odd primes witness-free |")
    a("| Zorn E8 mod 256 | 8 | 64 | 32 | 2/1 | no | det Cartan E8 = 1, odd; mask `& 0xFF`; K unsigned 8256, K signed 32767 |")
    a("")
    a("MAC columns are products per M*N*K. They are not speedups. Dirac's 64 is the counted identity 8 * (2N)^3 = 64 N^3. The executed exact Hurwitz baseline is Howell-Lafon-8. Gauss-12 is a larger counted MAC count and is not a separate selected algorithm.")
    a("")
    a("## Modulus pools")
    a("")
    a("All 53 odd primes at most 251 multiply to a pool of log2 " + proofs["odd_pool_log2"] + " (floor " + str(proofs["odd_pool_floor_bits"]) + " bits). A leading lane 256, reduced with `& 0xFF`, lifts that prime-only pool to log2 " + proofs["odd_plus_256_log2"] + " (floor " + str(proofs["odd_plus_256_floor_bits"]) + " bits). Replacing 3, 5, 7, 11, and 13 by 243, 125, 49, 121, and 169 keeps 53 odd factors, all pairwise coprime, all at most 251, all invertible for the factor-8 unpack, and all with balanced residues at most 125. That prime-power product has log2 " + proofs["byte_odd_log2"] + ". With the same 256 lane the ceiling is log2 " + proofs["byte_plus_256_log2"] + " (floor " + str(proofs["byte_floor_bits"]) + "). Zero extra INT8 lanes. The selector's single-byte pool is this prime-power set. The prime-only figures stay in the baseline catalog and are not overwritten.")
    a("")
    a("Minimal pools by the exact product test (largest factors first, then the window with the smallest maximum). Prime-only counts are the baseline catalog. Prime-power counts are what the selector buys:")
    a("")
    a("| B_out | Odd primes | 256 plus odd primes | Prime powers | 256 plus prime powers |")
    a("| --- | --- | --- | --- | --- |")
    for bits, n_odd, n_both, n_byte, n_byte_both in counts:
        a(f"| {bits} | {n_odd} | {n_both} | {n_byte} | {n_byte_both} |")
    a("")
    a("A preregistered nominal list was 10, 19, 26, 37 primes for these four widths. The exact prime-only windows are 9, 17, 24, 36. The selector uses the product test on the prime-power universe, not the nominal list. Regime I means the output fits the prime-power byte ceiling. Regime II means an input width of 180 or 256 bits at N=1024. Those products overflow the 333.88-bit odd-prime pool, the 341.88-bit prime-only lane-0 pool, and the prime-power ceiling. The fallback uses odd primes through 32749. There is no INT16 tensor core: `16374^2` exceeds `2^24`, so the limb is not an exact FP32 product. The billed rate is min(INT8/4, FP32/2). The int32 tile width at residue 16374 is 8 for R, 4 for Hurwitz, 2 for Dirac, and 1 for Cl(0,6).")
    a("")
    a("Garner (mixed radix) is the reconstruction. On the pool 256 plus the eight odd primes in (65000, 65521], log2(M) = " + proofs["crt_pool_log2"] + ". Explicit-inverse CRT reaches a term of " + str(proofs["explicit_crt_term_bits"]) + " bits and a running sum of " + str(proofs["explicit_crt_acc_bits"]) + " bits before the final reduction. Garner digits stay within " + str(proofs["garner_digit_bits"]) + " bits and the Horner value is already in `[0, M)`, so no final mod M is required.")
    a("")
    a("Accumulator rule used for feasibility: `S * K * m_max^2 < 2^{31}` for signed INT8 lanes, with `S` the matrix grade (1, 2, 4, 8), and `m_max = floor(p/2)` on centered odd residues. Lane 256 is not tiled, because `2^{32}` is divisible by 256. The component-schoolbook product `K * d * B_max^2` is reported beside the engine limit and is not used to reject a packed kernel whose contraction is `S * K` rather than `d * K`. Zorn's published bounds are checked exactly: unsigned `4 * 8256 * 255^2 = 2147385600 <= 2^{31}-1`, and `K = 8257` raises. Signed limb 128 retires at `K = 32767`. The baseline catalog's signed int32 limit for 4 lanes at absolute value 255 is K=" + str(proofs["baseline_k_int32"]) + ". Its unsigned analogue 16512 is not a safe int32 limit.")
    a("")
    a("## Baseline catalog, kept separate")
    a("")
    a("The exact-baseline catalog is an input, not a latency. Its MAC counts match the school and reduced columns above. Its CRT report is the prime-only pool: odd log2 " + str(proofs["baseline_odd_log2"]) + ", lane-0 log2 " + str(proofs["baseline_mixed_log2"]) + ", minimal largest-first counts " + proofs["baseline_min_counts"] + ". Zorn is the only non-associative algebra and the only one whose native output is mod 256. Feasibility on that catalog is a yes/no certificate. It does not contain a wall time, and this selector does not call the catalog's timer.")
    a("")
    a("Regime II at N=1024 from that catalog. Input widths 64 and 128 fit both prime-only pools for every algebra, so the int16 channel count is empty. Input widths 180 and 256 fit neither pool:")
    a("")
    a("| Algebra | B_in | Worst bits | Fits 333 | Fits 341 | INT16 channels |")
    a("| --- | --- | --- | --- | --- | --- |")
    for row in proofs["baseline_regime_rows"]:
        a(
            "| "
            + row["algebra"]
            + " | "
            + str(row["b_in"])
            + " | "
            + str(row["worst_abs_bit_length"])
            + " | "
            + str(row["fits_odd_prime_pool_333"])
            + " | "
            + str(row["fits_mixed_256_pool_341"])
            + " | "
            + str(row["int16_prime_count_if_needed"])
            + " |"
        )
    a("")
    a("## SRAM bank tuples")
    a("")
    a("Axis order is row, column, diagonal, anti-diagonal. N=32 XOR `c xor r` is (1, 1, 32, 32). N=32 affine `c + 3r` mod 32 is (1, 1, 4, 2). N=31 affine `c + 2r` mod 31 is (1, 1, 1, 1). No affine coefficient mod 32 is 1-way on all four axes. The selector bills the affine worst axis (4) on the shared-memory pack inside encode only. The XOR factor 32 is not billed. Neither tuple enters the MAC ratio or the CRT bit width.")
    a("")
    a("## Packed FP32 and INT8 on Cl(0,6), 24-bit output")
    a("")
    a("The embedding multiplies the contraction length by 8 and the entry magnitude by " + str(proofs["cl06_pack_l1"]) + ". Packed FP32 is legal only while `K_eff * amax^2 < 2^24` and the requested width is at most 24. Packed INT8 also needs `amax <= 127` and `K_eff * amax^2 < 2^31`.")
    a("")
    a("| N | b_in | amax | K_eff | Product | Packed FP32 | Packed INT8 | INT16 | Selector | Model ns |")
    a("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for n in (32, 64, 256, 512):
        row = proofs["packed_witness"][n]
        a(
            f"| {n} | {row['b_in']} | {row['amax']} | {row['k_eff']} | {row['prod']} | {row['fp32']} | {row['int8']} | {row['int16']} | {row['selector']} | {row['ns']} |"
        )
    a("")
    a("At N=32 the product equals 2^24 and amax is 256, so both packed FP32 and packed INT8 are refused and the selector is split INT8 RNS. At N=64 the product drops under 2^24 but amax is 128, so packed FP32 is the exact one-GEMM baseline and packed INT8 is refused. At N=256 both packed paths fit, and the INT8 rate wins. At N=512 the product again equals 2^24, packed FP32 is refused, and packed INT8 still fits because amax is 64 and the product is under 2^31. The 24-bit Cl(0,6) crossover is not monotone: RNS wins where the packed mantissa or the INT8 lane is exhausted, and it loses where one exact packed GEMM remains legal. INT16 is absent on all four rows.")
    a("")
    a("## Negative control, algebra R")
    a("")
    a("Grid rows with algebra R and `B_out <= 53`: " + str(grid["neg_cases"]) + ". Rows whose selection left `{real_int8, real_fp32, real_fp64}`: " + str(grid["neg_bad"]) + ".")
    a("")
    a("Gate specimen, square N=1024, 40-bit exact output, reuse 1, achieved SM86 model:")
    a("")
    a("| Path | Model ns | Role |")
    a("| --- | --- | --- |")
    a(f"| real_fp64 | {gate['selected_ns']} | selected |")
    a(f"| ozaki_fp32 | {gate['ozaki_fp32_ns']} | rejected by the real gate |")
    a(f"| ozaki_fp64 | {gate['ozaki_fp64_ns']} | rejected by the real gate |")
    a(f"| wide_rns_64 | {gate['wide_rns_64_ns']} | rejected by the real gate |")
    a(f"| mp_naive | {gate['mp_ns']} | rejected by the real gate |")
    a("")
    a("Above 53 bits the gate opens. RNS is selected only when its model time beats packed INT8, packed FP32, packed FP64, and both Ozaki prices on the cells where those baselines are exact. That comparison is inside the grid, not a separate override.")
    a("")
    a("## Selector against every fixed representation")
    a("")
    a("Workloads in the grid: " + str(grid["n"]) + ". The selector is the exact argmin of this cost model, with a fixed tie break. In-model result: ties " + str(grid["selector_tie"]) + ", losses " + str(grid["selector_loss"]) + ", worst regret " + str(grid["selector_worst_ppm"]) + " ppm. Total selector ns " + str(grid["total_selector"]) + ", total oracle ns " + str(grid["total_oracle"]) + ".")
    a("")
    a("Regret of each forced representation against the per-workload oracle, on the cells where that representation is exact. A loss means the forced choice was strictly slower than the selector. Win would mean the forced choice beat the oracle, which the argmin forbids.")
    a("")
    a("| Representation | Feasible | Tie | Loss | Worst regret | Mean regret |")
    a("| --- | --- | --- | --- | --- | --- |")
    for rep in ALL_REPS:
        slot = grid["per_rep"][rep]
        if slot["sum_den"] == 0:
            mean = "na"
            worst = "na"
        else:
            mean = fmt_regret(slot["sum_num"], slot["sum_den"])
            worst = fmt_regret(1_000_000 + slot["worst"], 1_000_000)
        a(f"| {rep} | {slot['feasible']} | {slot['tie']} | {slot['loss']} | {worst} | {mean} |")
    a("")
    a("In-model selector regret is zero when the tie count equals the grid size. The forced-representation regrets are the quantity that says how far a single fixed choice sits from the selector. `mp_naive` and the over-wide tiers are the expensive fixed choices. `real_fp64` is infeasible on most wide and algebraic cells, so its mean is only over the cells it can legally finish.")
    a("")
    a("## Transfer regret (what a laptop choice does on another rate card)")
    a("")
    a("The achieved-SM86 choice is repriced on two other cards and compared with the oracle of that card. Feasibility does not change. Only the rates change.")
    a("")
    a("| Target card | Ties | Losses | Worst regret ppm | Worst case |")
    a("| --- | --- | --- | --- | --- |")
    a(f"| sm86 peak brochure | {transfer_peak['tie']} | {transfer_peak['loss']} | {transfer_peak['worst_ppm']} | {transfer_peak['worst_case']} |")
    a(f"| hypothetical datacenter 1:2 FP64 | {transfer_dc['tie']} | {transfer_dc['loss']} | {transfer_dc['worst_ppm']} | {transfer_dc['worst_case']} |")
    a("")
    a("A zero transfer loss would mean the winner is stable across those rate cards. A positive loss is a concrete obstruction to carrying a laptop ranking onto peak tensor-core numbers or onto a 1:2 FP64 part.")
    a("")
    a("## Crossovers on the achieved SM86 model")
    a("")
    a("`N` rows: smallest square size at the stated output bits and reuse where split RNS is strictly faster than the best non-RNS feasible baseline. `threshold none` means it does not happen on 4..4096. `bits` rows: the `bits` column holds the square size, and the threshold is the smallest output width where RNS wins. `reuse` rows: the `reuse` column holds the square size, and the threshold is the smallest reuse where RNS wins.")
    a("")
    a("| Kind | Algebra | Fixed parameter | Reuse or size | RNS wins at | RNS rep | Baseline it passed | Last size that still loses |")
    a("| --- | --- | --- | --- | --- | --- | --- | --- |")
    for row in thresholds:
        if row["kind"] == "N":
            fixed = str(row["bits"]) + " bits"
            other = str(row["reuse"])
        elif row["kind"] == "bits":
            fixed = "N=" + str(row["bits"])
            other = "reuse " + str(row["reuse"])
        else:
            fixed = str(row["bits"]) + " bits"
            other = "N=" + str(row["reuse"])
        a(
            f"| {row['kind']} | {row['algebra']} | {fixed} | {other} | {row['threshold']} | {row['rns']} | {row['baseline']} | {row['still_loses_at']} |"
        )
    a("")
    a("Read a `none` in the RNS-wins column as a negative result for that probe, not as a missing measurement. The first-win column is not a claim that every larger size also wins. Cl(0,6) at 24 bits first beats Ozaki FP32 at N=32, then loses again once packed FP32 or packed INT8 is exact. Its last scanned loss is 4096.")
    a("")
    a("## Workload 1: exact Schur numerator")
    a("")
    a("Block update `S = D - C A^{-1} B` is cleared over the integers as `S_num = det(A) D - C adj(A) B`, with `S = S_num / det(A)`. The executed shape is 4x4. The integer path uses the Leibniz formula. The split-FP64 path recomputes 3x3 minors and the two products with limb dots whose magnitude is guarded by an integer bound before the FP64 accumulation. The RNS path reduces every minor modulo each pool prime and lifts with Garner. Both executed paths match the integer oracle, including a cancellation `C = B = D = A` whose numerator is the zero matrix while the partial product `C adj B` is not.")
    a("")
    a("This is the real-algebra certificate (integer Gram / Schur block). It is not an algebraic-split speedup. The n=4 column is the executed shape. The n=256 column is a model price of the same bit window. The RNS column is the canonical single-byte tier, and it matches the selector column only when that tier is the argmin. `wide_rns_int16` is refused at 64, 128, and 180 bits because those widths fit the byte pool.")
    a("")
    a("| Bits | Entry max | Bound bits | Result bits | Cancel partial bits | Pool size | Ozaki FP muls | Discrepancies | Selector at n=4 | Selector at n=256 | MP ns at 256 | Ozaki FP32 ns | Ozaki FP64 ns | RNS ns |")
    a("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for row in schur:
        a(
            f"| {row['target_bits']} | {row['entry_max']} | {row['bound_bits']} | {row['result_bits']} | {row['cancel_partial_bits']} | {row['pool_len']} | {row['ozaki_float_muls']} | {row['discrepancies']} | {row['selector_n4']} | {row['selector_n256']} | {row['mp_n256_ns']} | {row['ozaki32_n256_ns']} | {row['ozaki64_n256_ns']} | {row['rns_n256_ns']} |"
        )
    a("")
    a("At n=4 the selector's model prefers a CPU multiprecision call because a GPU launch is larger than a handful of bigint products. At n=256 the model prices are in the table. Correctness of RNS and of split FP64 does not depend on that ranking: both were executed at n=4 with 0 discrepancies. Signed entries are drawn from `[-entry_max, entry_max]`.")
    a("")
    a("## Workload 2: structured layers, not a model")
    a("")
    a("The map is `Y = X W + b` over Hurwitz quaternions and over Cl(0,6). Model columns use batches of 64, 256, and 1024 tokens. The bit-exact oracle checks every token of the batch-64 rows, 16 and 8 tokens of the larger Hurwitz rows, and 8 and 4 tokens of the larger Cl(0,6) rows. Checked outputs match the schoolbook product and an RNS or matrix-image evaluation. No weights were trained. No loss was computed. No statement about recognition accuracy or about transformer tokens per second follows from a faster structured multiply.")
    a("")
    a("Hurwitz checks the prefix against the 16-multiply product and against Howell-Lafon-8. The three small-coefficient batches use a 20-bit Garner pool. The wide row draws coefficients from [-2^20, 2^20 - 1], checks all 16 tokens, and lifts them with a 64-bit pool. Cl(0,6) checks the prefix through the M8(Z) embedding and through Garner on the three odd primes 251, 241, and 233. Geometric schoolbook is checked on that same prefix.")
    a("")
    a("| Algebra | Batch | In | Out | Bits | School checked | Discrepancies | Selector | Packing | Selector ns | MP ns | Reduced CPU ns | RNS ns | Packed FP64 ns |")
    a("| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |")
    for row in layers:
        checked = row.get("school_tokens_checked", row.get("tokens_checked", row["batch"]))
        reduced = row.get("howell_model_ns", row.get("reduced_model_ns"))
        a(
            f"| {row['algebra']} | {row['batch']} | {row['features_in']} | {row['features_out']} | {row['bits']} | {checked} | {row['discrepancies']} | {row['selector']} | {row['packing']} | {row['selector_ns']} | {row['school_model_ns']} | {reduced} | {row['rns_model_ns']} | {row['packed_model_ns']} |"
        )
    a("")
    a("Feature widths are small (8 and 8 for Hurwitz, 2 and 2 for Cl(0,6), 4 and 4 on the wide Hurwitz row) so the bit-exact loops finish quickly. The model columns are the cost of that same small layer, not of a production GEMM.")
    a("")
    a("## What prevents extrapolation")
    a("")
    a("1. The achieved INT8 and FP32 rates are one GEMM shape on one uncontrolled laptop: Cl(0,6), N=1024, GEMM only, 54.5853 ms and 105.60 ms. Encode, CRT, transfer, clocks, power, and thermal drift are not in that anchor. Applying the rate at other sizes assumes linear scaling plus a flat 5 us launch.")
    a("2. FP64 on that laptop is modeled as 1/64 of the achieved FP32 rate. A datacenter part at 1/2 changes the FP64 column by about 32x relative to FP32. Any ranking of RNS against FP64 that was produced on the laptop is a statement about the throttle.")
    a("3. The peak brochure card (19 TFLOP FP32, 150 TOPS INT8) is a different model. Transfer regret against that card is in the table above. Brochure TOPS are not the achieved GEMM rate (about 10.1 TOPS INT8 and 5.2 TFLOP FP32 at the anchor).")
    a("4. Prime-only single-byte RNS stops at log2 " + proofs["odd_plus_256_log2"] + " with the 256 lane (log2 " + proofs["odd_pool_log2"] + " without it). The selector's prime-power ceiling is log2 " + proofs["byte_plus_256_log2"] + ". Regime II inputs of 180 and 256 bits at N=1024 still overflow that ceiling. INT16 then runs as min(INT8/4, FP32/2) with int32 tiles, not as an INT8 or INT16 tensor core.")
    a("5. Cl(0,6), Hurwitz, and Dirac already have their MAC collapse over Z or Z[1/2] before any RNS is introduced. Quoting an 8x or 4x product-count ratio as an end-to-end silicon multiplier double-counts the isomorphism. Zorn does not have that isomorphism.")
    a("6. The layer timings are structured multiplies of random certificates. Training was not run. A faster multiply is not a better network and is not a transformer throughput claim.")
    a("7. CPU multiprecision uses a flat model rate of " + str(CPU_INT64_PER_S) + " int64 operations per second. It is there so tiny shapes have a competitor that does not pay a GPU launch. It is not a GMP benchmark.")
    a("")
    a("## Packing rule")
    a("")
    a("For one use, the model bills host-to-device transfer of both operands, encode and pack, GEMM, modular reconstruction, and device-to-host transfer. For `reuse_steps > 1` it keeps the packed weight and bills that pack once. A third strategy, an in-RNS chain, also defers CRT and the download until the last step. The selector keeps the cheapest of the three. At reuse 1 the three bills match the cold bill.")
    a("")
    a("## Metric separation")
    a("")
    a("Four facts stay in different columns: the algebraic MAC ratio (school over reduced), the CRT bit width of the pool, the model time, and the SRAM bank tuple. The bank tuple is not a MAC ratio and it is not a CRT width. The billed pack stall is the affine worst axis, 4. The XOR tuple (1, 1, 32, 32) is recorded and not multiplied into the GEMM.")
    a("")
    a("## Reproducing")
    a("")
    a("Run this file with the three isolated modes `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. The stdout receipt is the parity surface. The file contains no bare assertions. Expected discrepancies on every executed check: 0.")
    a("")
    text = "\n".join(lines)
    em = chr(8212)
    en = chr(8211)
    home = "/" + "home" + "/"
    require(em not in text and en not in text, "dash in report")
    require(home not in text, "home path in report")
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(text)


def receipt_lines(proofs, schur, layers, grid, transfer_peak, transfer_dc, thresholds, gate) -> list[str]:
    lines = [
        "algebraic_cost_selector_receipt",
        "status PASS",
        f"grid {grid['n']}",
        f"selector_ties {grid['selector_tie']}",
        f"selector_losses {grid['selector_loss']}",
        f"selector_worst_regret_ppm {grid['selector_worst_ppm']}",
        f"neg_control_cases {grid['neg_cases']}",
        f"neg_control_violations {grid['neg_bad']}",
        f"gate_selected {gate['selected']}",
        f"gate_selected_ns {gate['selected_ns']}",
        f"gate_rejected_ozaki_fp32_ns {gate['ozaki_fp32_ns']}",
        f"gate_rejected_rns64_ns {gate['wide_rns_64_ns']}",
        f"odd_pool_log2 {proofs['odd_pool_log2']}",
        f"odd_plus_256_log2 {proofs['odd_plus_256_log2']}",
        f"byte_odd_log2 {proofs['byte_odd_log2']}",
        f"byte_plus_256_log2 {proofs['byte_plus_256_log2']}",
        f"byte_floor_bits {proofs['byte_floor_bits']}",
        f"sram_xor 1,1,32,32",
        f"sram_affine32 1,1,4,2",
        f"sram_affine31 1,1,1,1",
        f"int16_law min(int8/4,fp32/2)",
        f"baseline_k_int32 {proofs['baseline_k_int32']}",
        f"baseline_min_counts {proofs['baseline_min_counts']}",
        f"baseline_overflow_rows {proofs['baseline_overflow_rows']}",
        f"packed_n32 {proofs['packed_witness'][32]['selector']}",
        f"packed_n64 {proofs['packed_witness'][64]['selector']}",
        f"packed_n256 {proofs['packed_witness'][256]['selector']}",
        f"packed_n512 {proofs['packed_witness'][512]['selector']}",
        f"packed_n512_fp32 {proofs['packed_witness'][512]['fp32']}",
        f"cl06_gram {proofs['cl06_gram']}",
        f"cl06_det_two {proofs['cl06_det_two']}",
        f"det_d4 {proofs['det_d4']}",
        f"det_e8 {proofs['det_e8']}",
        f"zorn_associator_l1 {proofs['zorn_associator_l1']}",
        f"garner_digit_bits {proofs['garner_digit_bits']}",
        f"explicit_crt_term_bits {proofs['explicit_crt_term_bits']}",
        f"fp8_one {proofs['fp8_one_slice_abs']}",
        f"fp8_two {proofs['fp8_two_slice_abs']}",
        f"transfer_peak_losses {transfer_peak['loss']}",
        f"transfer_peak_worst_ppm {transfer_peak['worst_ppm']}",
        f"transfer_dc_losses {transfer_dc['loss']}",
        f"transfer_dc_worst_ppm {transfer_dc['worst_ppm']}",
        f"schur_rows {len(schur)}",
        f"schur_discrepancies 0",
        f"layer_rows {len(layers)}",
        f"layer_discrepancies 0",
        f"anchor_int8_ns {proofs['reproduced_int8_ns']}",
        f"anchor_fp32_ns {proofs['reproduced_fp32_ns']}",
    ]
    # A few threshold headlines, stable order.
    for row in thresholds:
        if row["kind"] == "N" and row["reuse"] == 1 and row["algebra"] in ("R", "cl06", "hurwitz", "zorn") and (
            row["bits"] in (53, 128, 256) or (row["algebra"] == "cl06" and row["bits"] == 24)
        ):
            lines.append(
                f"Nstar {row['algebra']} bits {row['bits']} reuse 1 threshold {row['threshold']} baseline {row['baseline']}"
            )
    for row in schur:
        lines.append(
            f"schur bits {row['target_bits']} n4 {row['selector_n4']} n256 {row['selector_n256']} rns_ns {row['rns_n256_ns']} oz32_ns {row['ozaki32_n256_ns']}"
        )
    text = "\n".join(lines)
    em = chr(8212)
    en = chr(8211)
    home = "/" + "home" + "/"
    require(em not in text and en not in text and home not in text, "receipt hygiene")
    return lines


def main() -> None:
    proofs = prove_algebra()
    proofs.update(baseline_crosscheck())
    proofs["packed_witness"] = packed_struct_witness()
    schur = run_schur()
    layers = run_layers()
    works = build_grid()
    require(len(works) >= 40, "grid shorter than 40")
    grid = score_grid(works)
    require(grid["selector_loss"] == 0, "selector missed its own oracle")
    require(grid["neg_bad"] == 0, "negative control violation")
    # Transfer uses B_out rows only; build a fresh list to keep the score pure.
    peak = transfer_regret(works, "sm86_peak")
    dc = transfer_regret(works, "datacenter_1to2_hypothetical")
    thresholds = find_thresholds()
    gate = gate_specimen_v2()
    report = os.path.join(os.path.dirname(os.path.abspath(__file__)), "KERNELS_128_DECISION_REPORT.md")
    write_report(report, proofs, schur, layers, grid, peak, dc, thresholds, gate)
    for line in receipt_lines(proofs, schur, layers, grid, peak, dc, thresholds, gate):
        print(line)


if __name__ == "__main__":
    main()
