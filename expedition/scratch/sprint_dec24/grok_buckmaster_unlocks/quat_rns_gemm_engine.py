#!/usr/bin/env python3
"""Exact quaternion RNS GEMM: H(Z)/(p) ~= M_2(F_p) for every odd prime.

Python integers are the oracle. A small C kernel performs the modular
2N x 2N product. NumPy times Ozaki's 21 fused FP64 dgemms against the
same shapes. Exact checks use only int arithmetic.
"""

from __future__ import annotations

import ctypes
import math
import subprocess
import time
from pathlib import Path


_LIB = None
_KERNEL_C = r"""
#include <stdint.h>
#include <stdlib.h>

static int32_t modp(int64_t z, int p) {
    int64_t r = z % (int64_t)p;
    if (r < 0) r += p;
    return (int32_t)r;
}

/* A, B are component-major: ((c * rows + i) * inner + k).
   C is the same layout for the M x N product, residues in [0, p).
   The product is the real (2M) x (2K) by (2K) x (2N) GEMM of phi(q),
   then phi inverse. Inner axis of that GEMM is 2K. */
int quat_mod_gemm(const int32_t *A, const int32_t *B, int32_t *C,
                  int M, int K, int N, int p, int x, int y) {
    int32_t *Ar, *Br, *Cr;
    int i, j, k;
    if (p <= 2 || (p & 1) == 0 || M < 0 || K < 0 || N < 0) return 1;
    Ar = (int32_t *)malloc(sizeof(int32_t) * (size_t)(2 * M) * (size_t)(2 * K));
    Br = (int32_t *)malloc(sizeof(int32_t) * (size_t)(2 * K) * (size_t)(2 * N));
    Cr = (int32_t *)malloc(sizeof(int32_t) * (size_t)(2 * M) * (size_t)(2 * N));
    if (!Ar || !Br || !Cr) {
        free(Ar); free(Br); free(Cr);
        return 2;
    }
    for (i = 0; i < M; i++) {
        for (k = 0; k < K; k++) {
            int64_t q0 = A[(0 * M + i) * K + k];
            int64_t q1 = A[(1 * M + i) * K + k];
            int64_t q2 = A[(2 * M + i) * K + k];
            int64_t q3 = A[(3 * M + i) * K + k];
            int64_t e00 = q0 + q1 * x + q3 * y;
            int64_t e01 = q1 * y - q2 - q3 * x;
            int64_t e10 = q1 * y + q2 - q3 * x;
            int64_t e11 = q0 - q1 * x - q3 * y;
            Ar[(2 * i) * (2 * K) + (2 * k)] = modp(e00, p);
            Ar[(2 * i) * (2 * K) + (2 * k + 1)] = modp(e01, p);
            Ar[(2 * i + 1) * (2 * K) + (2 * k)] = modp(e10, p);
            Ar[(2 * i + 1) * (2 * K) + (2 * k + 1)] = modp(e11, p);
        }
    }
    for (k = 0; k < K; k++) {
        for (j = 0; j < N; j++) {
            int64_t q0 = B[(0 * K + k) * N + j];
            int64_t q1 = B[(1 * K + k) * N + j];
            int64_t q2 = B[(2 * K + k) * N + j];
            int64_t q3 = B[(3 * K + k) * N + j];
            int64_t e00 = q0 + q1 * x + q3 * y;
            int64_t e01 = q1 * y - q2 - q3 * x;
            int64_t e10 = q1 * y + q2 - q3 * x;
            int64_t e11 = q0 - q1 * x - q3 * y;
            Br[(2 * k) * (2 * N) + (2 * j)] = modp(e00, p);
            Br[(2 * k) * (2 * N) + (2 * j + 1)] = modp(e01, p);
            Br[(2 * k + 1) * (2 * N) + (2 * j)] = modp(e10, p);
            Br[(2 * k + 1) * (2 * N) + (2 * j + 1)] = modp(e11, p);
        }
    }
    for (i = 0; i < 2 * M; i++) {
        for (j = 0; j < 2 * N; j++) {
            int64_t s = 0;
            for (k = 0; k < 2 * K; k++) {
                s += (int64_t)Ar[i * (2 * K) + k] * (int64_t)Br[k * (2 * N) + j];
            }
            Cr[i * (2 * N) + j] = modp(s, p);
        }
    }
    {
        int64_t inv2 = 1;
        int64_t base = 2 % p;
        int exp = p - 2;
        while (exp) {
            if (exp & 1) inv2 = (inv2 * base) % p;
            base = (base * base) % p;
            exp >>= 1;
        }
        for (i = 0; i < M; i++) {
            for (j = 0; j < N; j++) {
                int64_t a00 = Cr[(2 * i) * (2 * N) + (2 * j)];
                int64_t a01 = Cr[(2 * i) * (2 * N) + (2 * j + 1)];
                int64_t a10 = Cr[(2 * i + 1) * (2 * N) + (2 * j)];
                int64_t a11 = Cr[(2 * i + 1) * (2 * N) + (2 * j + 1)];
                int64_t q0 = modp((a00 + a11) * inv2, p);
                int64_t q2 = modp((a10 - a01) * inv2, p);
                int64_t s = modp((a00 - a11) * inv2, p);
                int64_t t = modp((a01 + a10) * inv2, p);
                int64_t q1 = modp(-((int64_t)x) * s - (int64_t)y * t, p);
                int64_t q3 = modp(-((int64_t)y) * s + (int64_t)x * t, p);
                C[(0 * M + i) * N + j] = (int32_t)q0;
                C[(1 * M + i) * N + j] = (int32_t)q1;
                C[(2 * M + i) * N + j] = (int32_t)q2;
                C[(3 * M + i) * N + j] = (int32_t)q3;
            }
        }
    }
    free(Ar); free(Br); free(Cr);
    return 0;
}
"""


def odd_primes_through(limit):
    primes = []
    for n in range(3, limit + 1, 2):
        if all(n % d != 0 for d in range(3, math.isqrt(n) + 1, 2)):
            primes.append(n)
    return primes


ODD_PRIMES_251 = odd_primes_through(251)


def lagrange_witness(p):
    """Return x, y in 0..p-1 with x*x + y*y ≡ -1 (mod p). Exists for every odd prime."""
    for x in range(p):
        rem = (-1 - x * x) % p
        for y in range(p):
            if (y * y) % p == rem:
                return x, y
    raise RuntimeError("no Lagrange witness mod %d" % p)


def hamilton(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def qadd(a, b):
    return tuple(a[i] + b[i] for i in range(4))


def phi_entries(q, p, x, y):
    q0, q1, q2, q3 = (c % p for c in q)
    return (
        (q0 + q1 * x + q3 * y) % p,
        (q1 * y - q2 - q3 * x) % p,
        (q1 * y + q2 - q3 * x) % p,
        (q0 - q1 * x - q3 * y) % p,
    )


def phi_inverse(entries, p, x, y):
    a00, a01, a10, a11 = (e % p for e in entries)
    inv2 = pow(2, -1, p)
    q0 = ((a00 + a11) * inv2) % p
    q2 = ((a10 - a01) * inv2) % p
    s = ((a00 - a11) * inv2) % p
    t = ((a01 + a10) * inv2) % p
    q1 = (-x * s - y * t) % p
    q3 = (-y * s + x * t) % p
    return (q0, q1, q2, q3)


def mat2_mul(a, b, p):
    a00, a01, a10, a11 = a
    b00, b01, b10, b11 = b
    return (
        (a00 * b00 + a01 * b10) % p,
        (a00 * b01 + a01 * b11) % p,
        (a10 * b00 + a11 * b10) % p,
        (a10 * b01 + a11 * b11) % p,
    )


def quat_gemm_int(left, right):
    """left is M x K, right is K x N, entries are 4-tuples of int."""
    m = len(left)
    k = len(left[0]) if m else 0
    n = len(right[0]) if right else 0
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            acc = (0, 0, 0, 0)
            for t in range(k):
                acc = qadd(acc, hamilton(left[i][t], right[t][j]))
            row.append(acc)
        out.append(row)
    return out


def complex_gemm_int(left, right):
    m = len(left)
    k = len(left[0]) if m else 0
    n = len(right[0]) if right else 0
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            re = 0
            im = 0
            for t in range(k):
                a, b = left[i][t]
                c, d = right[t][j]
                re += a * c - b * d
                im += a * d + b * c
            row.append((re, im))
        out.append(row)
    return out


def complex_to_quat(z):
    """a + b i_C  ->  a + b j, whose real 2x2 block is [[a, -b], [b, a]] over Z."""
    a, b = z
    return (a, 0, b, 0)


def crt_center(residues, moduli):
    prod = 1
    for mod in moduli:
        prod *= mod
    acc = 0
    for residue, mod in zip(residues, moduli):
        cofactor = prod // mod
        acc += (residue % mod) * cofactor * pow(cofactor, -1, mod)
    acc %= prod
    if acc > prod // 2:
        acc -= prod
    return acc


def component_bound(k, entry_max):
    """Each Hamilton component of a length-K product is at most this large."""
    return 4 * k * entry_max * entry_max


def crt_product_ok(moduli, k, entry_max):
    prod = 1
    for mod in moduli:
        prod *= mod
    # Odd modulus product: centered residues cover |c| <= (P-1)/2.
    return prod >= 8 * k * entry_max * entry_max + 1


def _flatten(matrix):
    m = len(matrix)
    k = len(matrix[0])
    comps = [0] * (4 * m * k)
    for i in range(m):
        for t in range(k):
            for c in range(4):
                comps[(c * m + i) * k + t] = matrix[i][t][c]
    return comps, m, k


def load_kernel():
    global _LIB
    if _LIB is not None:
        return _LIB
    src = Path("/tmp/quat_rns_gemm_kernel.c")
    so = Path("/tmp/quat_rns_gemm_kernel.so")
    src.write_text(_KERNEL_C)
    cmd = ["gcc", "-O2", "-fPIC", "-shared", "-std=c11", "-Wall", "-Wextra", "-Werror",
           "-o", str(so), str(src)]
    subprocess.check_call(cmd)
    lib = ctypes.CDLL(str(so))
    lib.quat_mod_gemm.argtypes = [
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ]
    lib.quat_mod_gemm.restype = ctypes.c_int
    _LIB = lib
    return lib


def _c_array(values, p):
    """Reduce each entry into [0, p) before the signed int32 cast.

    A raw cast of 2^31 becomes -2^31. That residue is not 2^31 modulo an
    odd prime, and the CRT then reconstructs the wrapped value.
    """
    modulus = int(p)
    if modulus <= 1:
        raise ValueError("modulus")
    reduced = [int(v) % modulus for v in values]
    if any(v >= (1 << 31) for v in reduced):
        raise ValueError("reduced residue does not fit in int32")
    return (ctypes.c_int32 * len(reduced))(*reduced)


def quat_mod_gemm(left, right, p, x, y):
    lib = load_kernel()
    a_flat, m, k = _flatten(left)
    b_flat, k2, n = _flatten(right)
    if k2 != k:
        raise ValueError("inner dimensions differ")
    out_buf = (ctypes.c_int32 * (4 * m * n))()
    rc = lib.quat_mod_gemm(
        _c_array(a_flat, p), _c_array(b_flat, p), out_buf, m, k, n, int(p), int(x), int(y)
    )
    if rc != 0:
        raise RuntimeError("quat_mod_gemm rc %d" % rc)
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            row.append(tuple(int(out_buf[(c * m + i) * n + j]) for c in range(4)))
        out.append(row)
    return out


def quat_gemm_rns(left, right, primes):
    """Exact integer quaternion GEMM by CRT over `primes`."""
    m = len(left)
    k = len(left[0])
    n = len(right[0])
    entry_max = 0
    for row in left + right:
        for entry in row:
            for comp in entry:
                entry_max = max(entry_max, abs(comp))
    if not crt_product_ok(primes, k, entry_max):
        raise ValueError("modulus product does not cover 8*K*M^2+1")
    residues = [[[[] for _ in range(4)] for _ in range(n)] for _ in range(m)]
    for p in primes:
        x, y = lagrange_witness(p)
        got = quat_mod_gemm(left, right, p, x, y)
        for i in range(m):
            for j in range(n):
                for c in range(4):
                    residues[i][j][c].append(got[i][j][c])
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            row.append(tuple(crt_center(residues[i][j][c], primes) for c in range(4)))
        out.append(row)
    return out


def primes_for_bound(k, entry_max, pool=None):
    pool = ODD_PRIMES_251 if pool is None else pool
    chosen = []
    for p in pool:
        chosen.append(p)
        if crt_product_ok(chosen, k, entry_max):
            return chosen
    raise ValueError("prime pool cannot cover the product bound")


def k_max_signed(accum_bits, mu):
    """Largest K with K * mu^2 <= 2^(accum_bits-1) - 1."""
    if mu <= 0:
        raise ValueError("mu")
    return ((1 << (accum_bits - 1)) - 1) // (mu * mu)


def ozaki_slice_bits(inner):
    """Largest b with inner * 2^(2b) <= 2^53. inner >= 1."""
    if inner < 1:
        raise ValueError("inner")
    log_inner = (inner - 1).bit_length()
    return (53 - log_inner) // 2


def ozaki_plan(inner, target_bits, fused):
    bits = ozaki_slice_bits(2 * inner if fused else inner)
    if bits < 1:
        raise ValueError("inner too long for an FP64-exact slice")
    slices = (target_bits + bits - 1) // bits
    calls = slices * (slices + 1) // 2 if fused else slices * slices
    return {
        "inner": inner,
        "fused": int(fused),
        "slice_bits": bits,
        "slices": slices,
        "dgemm_calls": calls,
        "target_bits": target_bits,
    }


def de_groote_counts(n):
    """Multiply counts for one n by n quaternion product.

    Hamilton spends 16 n^3. De Groote's 8-multiply formula spends 8 n^3.
    The blocked real GEMM spends (2n)^3, which equals 8 n^3.
    """
    if n < 1:
        raise ValueError("n")
    naive = 16 * n * n * n
    eight = 8 * n * n * n
    embed = (2 * n) * (2 * n) * (2 * n)
    return {
        "n": n,
        "naive16": naive,
        "degroot8": eight,
        "embed": embed,
        "naive_over_embed": naive // embed,
        "degroot_over_embed": eight // embed,
    }


def binary64_places():
    """Place counts for finite binary64. Every value is an integer.

    The top binade's ulp is at 1023 - 52 = 971. The inclusive window from
    the subnormal unit -1074 through that ulp has length 2046. One finite
    value occupies -1074 through the high bit 1023 (2098 places). A product
    has unit place -2148 and high place 2046, endpoint span 4194, inclusive
    count 4195. The normal-only endpoint span is 2*(1023 - (-1022)) = 4090.
    """
    exp_lo = -1074
    high_bit = 1023
    ulp_top = high_bit - 52
    product_unit = 2 * exp_lo
    product_high = 2 * high_bit
    sub_span = product_high - product_unit
    return {
        "exp_lo": exp_lo,
        "ulp_top": ulp_top,
        "high_bit": high_bit,
        "window_inclusive": ulp_top - exp_lo + 1,
        "one_value_places": high_bit - exp_lo + 1,
        "product_unit": product_unit,
        "product_high": product_high,
        "subnormal_endpoint_span": sub_span,
        "normal_endpoint_span": 2 * (high_bit - (-1022)),
        "product_places_inclusive": sub_span + 1,
    }


def aligned_integer_bound(j_terms):
    """Largest integer in a common-scale sum of j_terms binary64 products.

    Each factor is one shared power of two times a significand of absolute
    value at most 2^53 - 1. The sum is that scale times an integer of size
    at most j_terms * (2^53 - 1)^2.
    """
    if j_terms < 0:
        raise ValueError("j")
    mantissa = (1 << 53) - 1
    return j_terms * mantissa * mantissa


def unaligned_numerator_bound(j_terms):
    """Largest numerator, at scale 2^{-2148}, of j_terms unaligned products.

    A finite binary64 is an integer multiple of 2^{-1074} of size at most
    (2^53 - 1) * 2^971. One product is an integer multiple of 2^{-2148} of
    size at most (2^53 - 1)^2 * 2^4090. This is the Kulisch integer. It is
    not the aligned significand bound.
    """
    if j_terms < 0:
        raise ValueError("j")
    mantissa = (1 << 53) - 1
    return j_terms * mantissa * mantissa * (1 << 4090)


def signed_modulus_power(bound):
    """Smallest power of two that is at least 2*bound + 1."""
    need = 2 * bound + 1
    if need <= 1:
        return 1
    if need & (need - 1) == 0:
        return need
    return 1 << need.bit_length()


def centered_residue(value, modulus):
    if modulus <= 0 or modulus % 2 == 0:
        raise ValueError("centered residues need a positive odd modulus")
    acc = int(value) % int(modulus)
    if acc > modulus // 2:
        acc -= modulus
    return acc


def fixed_point_tail(j_terms, bits):
    """Interval for the bits shifted out of a width-B fixed-point product.

    Each scaled factor is n + delta with n an integer, |n| <= 2^B - 1, and
    |delta| <= 1 in the fixed-point unit. A length-J sum is the integer sum
    of the n's plus theta, and |theta| <= J * (2^{B+1} - 1). The integer sum
    is the unique centered residue when P >= 2*J*(2^B - 1)^2 + 1. The
    reconstructed integer equals the scaled product when every delta is 0.
    unit_theta is 1: one exact partner times one unit tail moves the value
    by 1, which is a positive-radius ball.
    """
    if j_terms < 0 or bits < 0:
        raise ValueError("tail")
    cap = (1 << bits) - 1
    return {
        "bits": bits,
        "j_terms": j_terms,
        "theta_bound": j_terms * (2 * cap + 1),
        "integer_modulus": 2 * j_terms * cap * cap + 1,
        "unit_theta": 1 if j_terms > 0 else 0,
    }


def ozaki_stage13_account():
    """Stage-13 front K = 152642, 17-bit slices, six slices.

    Concatenation launches 6 gems of width K and 15 of width 2K: 21 calls,
    and 6 + 15*2 = 36 width-K equivalents. plain = K*(2^17-1)^2 is the
    symmetric AA^T slice bound. concat = 2*plain fits in binary64.
    karatsuba = K*(2*(2^17-1))^2 does not. Twenty-one genuine width-K gems
    are A_i A_j^T for i <= j, added as M + M^T outside binary64.
    """
    front = 152642
    bits = 17
    mask = (1 << bits) - 1
    slices = 6
    narrow = slices
    wide = slices * (slices - 1) // 2
    plain = front * mask * mask
    return {
        "front": front,
        "slice_bits": bits,
        "mask": mask,
        "slices": slices,
        "narrow_calls": narrow,
        "wide_calls": wide,
        "launches": narrow + wide,
        "width_k_equivalents": narrow + 2 * wide,
        "plain_dot": plain,
        "concat_dot": 2 * plain,
        "karatsuba_dot": front * (2 * mask) * (2 * mask),
        "symmetric_width_k_calls": slices * (slices + 1) // 2,
    }


def routh_even_constant():
    """Even-sector constant term a*b - sigma^2 at the audited endpoints.

    a = 9/5, b in {127/40, 16/5}, sigma^2 = 6. The upper constant term is
    144/25 - 6 = -6/25. The lower one is 1143/200 - 6 = -57/200. Both
    numerators are negative. Adding 6/25 to the upper term reaches 0.
    The degree-4 constant (a*b)^2 - sigma^4 is -1764/625 at the upper end,
    and the same 6/25 shift of a*b sends that constant to 0 as well.
    """
    const_hi_num, const_hi_den = -6, 25
    const_lo_num, const_lo_den = -57, 200
    degree4_num, degree4_den = -1764, 625
    if 144 - 6 * 25 != const_hi_num:
        raise RuntimeError("upper numerator")
    if 1143 - 6 * 200 != const_lo_num:
        raise RuntimeError("lower numerator")
    if const_hi_num * 8 != -48 or const_hi_den * 8 != 200:
        raise RuntimeError("upper reduction")
    if 144 * 144 - 36 * 625 != degree4_num or 25 * 25 != degree4_den:
        raise RuntimeError("degree-4 constant")
    if const_hi_num + 6 != 0:
        raise RuntimeError("margin reaches zero")
    if const_hi_num + 5 != -1:
        raise RuntimeError("radius 1/5")
    if const_hi_num + 7 != 1:
        raise RuntimeError("radius 7/25")
    # Distance to zero: 57/200 at the lower end, 6/25 = 48/200 at the upper end.
    if (-const_lo_num) - (-8 * const_hi_num) != 9:
        raise RuntimeError("lower extra distance")
    return {
        "const_hi_num": const_hi_num,
        "const_hi_den": const_hi_den,
        "const_lo_num": const_lo_num,
        "const_lo_den": const_lo_den,
        "degree4_num": degree4_num,
        "degree4_den": degree4_den,
        "margin_num": 6,
        "margin_den": 25,
        "tail_fifth_num": const_hi_num + 5,
        "tail_six_num": const_hi_num + 6,
        "tail_seven_num": const_hi_num + 7,
        "lower_extra_num": 9,
        "lower_extra_den": 200,
        "sign_hi": -1,
        "sign_lo": -1,
    }


def coprime_descending(candidates, count, avoid=()):
    kept = []
    for n in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(n, q) == 1 for q in list(avoid) + kept):
            kept.append(n)
    return kept


def has_root_of_minus_one(n):
    return any((x * x + 1) % n == 0 for x in range(n))


def gaussian_channel_plan(bits):
    """Reproduce residue_product.choose_moduli for a complex product of `bits` bits."""
    real = coprime_descending(range(256, 1, -1), 40)
    split = coprime_descending([n for n in range(255, 2, -2) if has_root_of_minus_one(n)], 22)
    inert = coprime_descending(range(256, 1, -1), 18, avoid=split)
    need = (1 << (bits + 9)) + (1 << (bits - 11))

    def prefix(mods, count):
        prod = 1
        for mod in mods[:count]:
            prod *= mod
        return prod

    real_count = next(c for c in range(len(real) + 1) if prefix(real, c) >= need)
    best = None
    for a in range(len(split) + 1):
        for b in range(len(inert) + 1):
            if prefix(split, a) * prefix(inert, b) >= need:
                channels = 2 * a + 3 * b
                if best is None or channels < best[0]:
                    best = (channels, a, b)
    channels, a, b = best
    return {
        "bits": bits,
        "real_channels": real_count,
        "naive4_channels": 4 * real_count,
        "karatsuba3_channels": 3 * real_count,
        "split_count": a,
        "inert_count": b,
        "opt_channels": channels,
    }


def minimal_moduli_for_product(moduli, need):
    prod = 1
    chosen = []
    for mod in moduli:
        chosen.append(mod)
        prod *= mod
        if prod >= need:
            return chosen, prod
    raise ValueError("moduli cannot cover the need")


def lcg_entries(seed, count, lo, hi):
    x = seed & 0x7FFFFFFF
    span = hi - lo + 1
    out = []
    for _ in range(count):
        x = (1103515245 * x + 12345) & 0x7FFFFFFF
        out.append(lo + (x % span))
    return out


def random_quat_matrix(m, k, lo, hi, seed):
    vals = lcg_entries(seed, m * k * 4, lo, hi)
    out = []
    t = 0
    for _i in range(m):
        row = []
        for _k in range(k):
            row.append(tuple(vals[t:t + 4]))
            t += 4
        out.append(row)
    return out


def random_complex_matrix(m, k, lo, hi, seed):
    vals = lcg_entries(seed, m * k * 2, lo, hi)
    out = []
    t = 0
    for _i in range(m):
        row = []
        for _k in range(k):
            row.append((vals[t], vals[t + 1]))
            t += 2
        out.append(row)
    return out


def octonion_associator_obstruction():
    """Cayley-Dickson on H. (e1 e2) e4 = - e1 (e2 e4), so O does not embed in M_k."""

    def conj(q):
        a, b, c, d = q
        return (a, -b, -c, -d)

    def omul(p, q):
        a, b = p
        c, d = q
        left = qadd(hamilton(a, c), tuple(-v for v in hamilton(d, conj(b))))
        right = qadd(hamilton(conj(a), d), hamilton(c, b))
        return (left, right)

    i = (0, 1, 0, 0)
    j = (0, 0, 1, 0)
    one = (1, 0, 0, 0)
    zero = (0, 0, 0, 0)
    e1 = (i, zero)
    e2 = (j, zero)
    e4 = (zero, one)
    left = omul(omul(e1, e2), e4)
    right = omul(e1, omul(e2, e4))
    summed = (qadd(left[0], right[0]), qadd(left[1], right[1]))
    return {
        "equal": int(left == right),
        "negatives": int(summed == (zero, zero)),
    }


def hurwitz_reduces_for_odd_p(p):
    """2*omega = 1+i+j+k, so omega ≡ 2^{-1}(1+i+j+k) lies in the Lipschitz span mod p."""
    inv2 = pow(2, -1, p)
    image = tuple((inv2 * c) % p for c in (1, 1, 1, 1))
    doubled = tuple((2 * c) % p for c in image)
    return doubled == (1, 1, 1, 1)


def self_test_exact():
    """0-bit-error checks. Returns integer counters. No binary64 values."""
    if len(ODD_PRIMES_251) != 53 or ODD_PRIMES_251[-1] != 251 or ODD_PRIMES_251[0] != 3:
        raise RuntimeError("expected 53 odd primes through 251")
    homo_fail = 0
    round_fail = 0
    c_fail = 0
    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    samples = [basis[i] for i in range(4)] + [(3, -5, 7, -11), (-9, 4, 0, 8)]
    partners = [(2, 1, -3, 5), (-4, 6, 1, -2)]
    for p in ODD_PRIMES_251:
        x, y = lagrange_witness(p)
        if (x * x + y * y + 1) % p != 0:
            homo_fail += 1
        if (-x * x - y * y) % p != 1:
            homo_fail += 1
        for q in samples:
            if phi_inverse(phi_entries(q, p, x, y), p, x, y) != tuple(c % p for c in q):
                round_fail += 1
        for a in samples:
            for b in partners:
                via_h = tuple(c % p for c in hamilton(a, b))
                via_m = phi_inverse(
                    mat2_mul(phi_entries(a, p, x, y), phi_entries(b, p, x, y), p), p, x, y
                )
                if via_h != via_m:
                    homo_fail += 1
        # Complex 2x2 block is phi(a + b j) over Z, hence mod every odd prime.
        for a_re, b_im in ((4, -7), (0, 1), (-3, 0)):
            block = phi_entries((a_re, 0, b_im, 0), p, x, y)
            expect = (a_re % p, (-b_im) % p, b_im % p, a_re % p)
            if block != expect:
                homo_fail += 1
        if not hurwitz_reduces_for_odd_p(p):
            homo_fail += 1
    # C kernel against Hamilton on every prime, then CRT against Z.
    left = random_quat_matrix(2, 3, -12, 12, 7)
    right = random_quat_matrix(3, 2, -12, 12, 11)
    exact = quat_gemm_int(left, right)
    for p in ODD_PRIMES_251:
        x, y = lagrange_witness(p)
        got = quat_mod_gemm(left, right, p, x, y)
        for i in range(2):
            for j in range(2):
                if got[i][j] != tuple(c % p for c in exact[i][j]):
                    c_fail += 1
    entry_max = 12
    primes = primes_for_bound(3, entry_max)
    reconstructed = quat_gemm_rns(left, right, primes)
    crt_fail = 0 if reconstructed == exact else 1
    # Full 53-prime CRT on a second draw.
    left2 = random_quat_matrix(2, 2, -5, 5, 19)
    right2 = random_quat_matrix(2, 2, -5, 5, 23)
    exact2 = quat_gemm_int(left2, right2)
    recon2 = quat_gemm_rns(left2, right2, ODD_PRIMES_251)
    crt_fail += 0 if recon2 == exact2 else 1
    # Complex matrices through the j-line, reconstructed over Z.
    cl = random_complex_matrix(2, 3, -15, 15, 29)
    cr = random_complex_matrix(3, 2, -15, 15, 31)
    c_exact = complex_gemm_int(cl, cr)
    q_left = [[complex_to_quat(z) for z in row] for row in cl]
    q_right = [[complex_to_quat(z) for z in row] for row in cr]
    # Values outside signed int32 must be reduced modulo p before the cast.
    # A raw c_int32 of 2^31 is -2^31. A raw c_int32 of 2^100 is 0, so the
    # product collapses to the zero quaternion.
    def expect_quat(left_q, right_q):
        entry_max = max(abs(c) for c in left_q + right_q)
        if not crt_product_ok(ODD_PRIMES_251, 1, entry_max):
            raise RuntimeError("53-prime product does not cover %d" % entry_max)
        got = quat_gemm_rns([[left_q]], [[right_q]], ODD_PRIMES_251)
        exact_q = hamilton(left_q, right_q)
        if got != [[exact_q]]:
            raise RuntimeError("wide product got %s" % (got,))

    expect_quat((1 << 31, 0, 0, 0), (1, 0, 0, 0))
    expect_quat((-(1 << 31) - 1, 0, 0, 0), (1, 0, 0, 0))
    expect_quat((1 << 100, 0, 0, 0), (-3, 0, 0, 0))
    expect_quat((1 << 100, 1 << 100, 1 << 100, 1 << 100), (-3, 1, -1, 2))
    expect_quat((-(1 << 150) - 7, 0, 0, 0), (1 << 10, -(1 << 9), 1 << 8, -(1 << 7)))
    # K=2. Low 32 bits of 2^120 are 0, so an unreduced cast returns 5.
    if not crt_product_ok(ODD_PRIMES_251, 2, 1 << 120):
        raise RuntimeError("53-prime product does not cover 2^120")
    cancel = quat_gemm_rns(
        [[((1 << 120), 0, 0, 0), (5, 0, 0, 0)]],
        [[(1, 0, 0, 0)], [(1, 0, 0, 0)]],
        ODD_PRIMES_251,
    )
    if cancel != [[((1 << 120) + 5, 0, 0, 0)]]:
        raise RuntimeError("cancel reconstructed %s" % (cancel,))
    try:
        quat_gemm_rns([[((1 << 170), 0, 0, 0)]], [[(1, 0, 0, 0)]], ODD_PRIMES_251)
    except ValueError:
        pass
    else:
        raise RuntimeError("170-bit entry should exceed the 53-prime product")
    q_got = quat_gemm_rns(q_left, q_right, primes_for_bound(3, 15))
    q_all = quat_gemm_rns(q_left, q_right, ODD_PRIMES_251)
    complex_fail = 0
    for got in (q_got, q_all):
        for i in range(2):
            for j in range(2):
                re, im = c_exact[i][j]
                if got[i][j] != (re, 0, im, 0):
                    complex_fail += 1
    # Real 2x2-blocked product equals the quaternion product mod every prime.
    block_fail = 0
    for p in (3, 5, 17, 251):
        x, y = lagrange_witness(p)
        ql = random_quat_matrix(2, 2, -20, 20, 40 + p)
        qr = random_quat_matrix(2, 2, -20, 20, 80 + p)
        qprod = quat_mod_gemm(ql, qr, p, x, y)
        # Build the blocked real matrices and multiply mod p in Python.
        def blocked(qmat, x, y, p):
            rows = []
            for row in qmat:
                top = []
                bot = []
                for entry in row:
                    e00, e01, e10, e11 = phi_entries(entry, p, x, y)
                    top.extend((e00, e01))
                    bot.extend((e10, e11))
                rows.append(top)
                rows.append(bot)
            return rows

        def real_mul(a, b, p):
            m = len(a)
            k = len(a[0])
            n = len(b[0])
            out = []
            for i in range(m):
                row = []
                for j in range(n):
                    s = 0
                    for t in range(k):
                        s += a[i][t] * b[t][j]
                    row.append(s % p)
                out.append(row)
            return out

        rb = real_mul(blocked(ql, x, y, p), blocked(qr, x, y, p), p)
        for i in range(2):
            for j in range(2):
                e00, e01, e10, e11 = phi_entries(qprod[i][j], p, x, y)
                if (rb[2 * i][2 * j], rb[2 * i][2 * j + 1], rb[2 * i + 1][2 * j], rb[2 * i + 1][2 * j + 1]) != (
                    e00, e01, e10, e11
                ):
                    block_fail += 1
    obs = octonion_associator_obstruction()
    if obs["equal"] != 0 or obs["negatives"] != 1:
        raise RuntimeError("octonion obstruction failed")
    # Sharpness of the CRT window: bound B = 36, P = 35 collides inside the window.
    bound = component_bound(1, 3)
    if bound != 36 or (36 % 35) != 1 or abs(36 - 35) > bound:
        raise RuntimeError("CRT sharpness example failed")
    total_fail = homo_fail + round_fail + c_fail + crt_fail + complex_fail + block_fail
    return {
        "odd_primes": len(ODD_PRIMES_251),
        "homo_fail": homo_fail,
        "round_fail": round_fail,
        "c_kernel_fail": c_fail,
        "crt_fail": crt_fail,
        "complex_fail": complex_fail,
        "block_fail": block_fail,
        "bit_errors": total_fail,
        "crt_primes_for_sample": len(primes),
        "octonion_associative": obs["equal"],
        "naive_mults_per_product": 16,
        "m2_mults_per_product": 8,
        "wide_int32_ok": 1,
    }


def _numpy():
    import numpy as np
    return np


def ozaki_fused_gemm(left, right, bits, slices):
    """Exact integer GEMM by concatenation-fused FP64 slices.

    Diagonal pairs are gems of width K. Off-diagonal pairs concatenate the
    two slices, so those gems have width 2K. For s slices this is
    s(s+1)/2 launches and s^2 width-K gems of multiply volume. Each slice
    gem must land in [-2^53, 2^53]. Shifted slices are summed in Python int.
    """
    np = _numpy()
    if left.ndim != 2 or right.ndim != 2 or left.shape[1] != right.shape[0]:
        raise ValueError("shape")
    mask = (1 << bits) - 1
    k = int(left.shape[1])
    if 2 * k * mask * mask > (1 << 53):
        raise ValueError("fused slice dot does not fit in binary64")

    def slices_of(mat):
        neg = mat < 0
        mag = np.where(neg, -mat, mat)
        parts = []
        for i in range(slices):
            digit = ((mag >> (i * bits)) & mask).astype(np.int64)
            if bool(np.any(neg)):
                digit = digit.copy()
                digit[neg] *= -1
            parts.append(digit.astype(np.float64))
        return parts

    left_s = slices_of(left)
    right_s = slices_of(right)
    m, n = left.shape[0], right.shape[1]
    acc = [[0 for _ in range(n)] for _ in range(m)]
    calls = 0
    t0 = time.perf_counter()
    partials = []
    for i in range(slices):
        partials.append((i + i, left_s[i] @ right_s[i]))
        calls += 1
        for j in range(i + 1, slices):
            merged_left = np.concatenate((left_s[i], left_s[j]), axis=1)
            merged_right = np.concatenate((right_s[j], right_s[i]), axis=0)
            partials.append((i + j, merged_left @ merged_right))
            calls += 1
    seconds_ns = int((time.perf_counter() - t0) * 1_000_000_000)
    for shift, block in partials:
        scale = 1 << (bits * shift)
        for i in range(m):
            for j in range(n):
                acc[i][j] += int(block[i, j]) * scale
    return acc, calls, seconds_ns


def integer_gemm(left, right):
    m, k = left.shape
    n = right.shape[1]
    out = [[0 for _ in range(n)] for _ in range(m)]
    for i in range(m):
        for j in range(n):
            s = 0
            for t in range(k):
                s += int(left[i, t]) * int(right[t, j])
            out[i][j] = s
    return out


def _benchmark_numpy():
    """Small exact Ozaki check, then a timed FP64 volume comparison.

    The timed section is a CPU BLAS proxy of arithmetic volume. It is not an
    INT8 tensor-core measurement.
    """
    np = _numpy()
    bits = 17
    slices = 6
    # Signed inputs whose magnitude fits in 6 slices of 17 bits.
    rng = np.random.default_rng(0)
    m = n = 4
    k = 32
    cap = (1 << (bits * slices - 1)) - 1
    # Keep entries inside 2^20 so the integer oracle is cheap and slices above bit 20 vanish.
    left = rng.integers(-1_000_000, 1_000_001, size=(m, k), dtype=np.int64)
    right = rng.integers(-1_000_000, 1_000_001, size=(k, n), dtype=np.int64)
    if int(np.max(np.abs(left))) > cap or int(np.max(np.abs(right))) > cap:
        raise RuntimeError("sample exceeds slice width")
    got, calls, small_ns = ozaki_fused_gemm(left, right, bits, slices)
    oracle = integer_gemm(left, right)
    ozaki_errors = 0
    for i in range(m):
        for j in range(n):
            if got[i][j] != oracle[i][j]:
                ozaki_errors += 1
    # Timed regime: b=17 still exact for K=4096 (fused inner 8192, 8192*2^34 = 2^47).
    tn = 64
    tk = 4096
    t_left = rng.integers(0, 1 << bits, size=(tn, tk), dtype=np.int64)
    t_right = rng.integers(0, 1 << bits, size=(tk, tn), dtype=np.int64)
    # Six slices, only the lowest populated, still issues 21 calls: the zero
    # slices are part of a 102-bit schedule (6*17=102).
    wide_left = t_left  # higher slices read as 0
    wide_right = t_right
    _got, timed_calls, ozaki_ns = ozaki_fused_gemm(wide_left, wide_right, bits, slices)
    # Check four corners against the integer dot. Higher slices are zero, so
    # the product equals the single 17-bit slice product.
    corner_errors = 0
    for i, j in ((0, 0), (0, tn - 1), (tn - 1, 0), (3, 5)):
        s = 0
        for t in range(tk):
            s += int(wide_left[i, t]) * int(wide_right[t, j])
        if _got[i][j] != s:
            corner_errors += 1
    # Volume proxy: one M_2 real GEMM has 8 n^2 K mults; naive Hamilton has 16.
    # Time both at n=64, K=2048 with FP64 BLAS.
    vn = 64
    vk = 2048
    a = rng.standard_normal((vn, vk))
    b = rng.standard_normal((vk, vn))
    a64 = rng.standard_normal((2 * vn, 2 * vk))
    b64 = rng.standard_normal((2 * vk, 2 * vn))
    # Warm the BLAS path, then time volume: 16 real (n,K,n) gemms versus one (2n,2K,2n).
    a @ b
    a64 @ b64
    t0 = time.perf_counter()
    for _ in range(16):
        a @ b
    naive_ns = int((time.perf_counter() - t0) * 1_000_000_000)
    t0 = time.perf_counter()
    a64 @ b64
    m2_ns = int((time.perf_counter() - t0) * 1_000_000_000)
    plan = ozaki_plan(152642, 102, True)
    return {
        "ozaki_small_calls": calls,
        "ozaki_small_errors": ozaki_errors,
        "ozaki_small_ns": small_ns,
        "ozaki_timed_calls": timed_calls,
        "ozaki_timed_n": tn,
        "ozaki_timed_k": tk,
        "ozaki_timed_ns": ozaki_ns,
        "ozaki_corner_errors": corner_errors,
        "naive16_proxy_ns": naive_ns,
        "m2_proxy_ns": m2_ns,
        "proxy_n": vn,
        "proxy_k": vk,
        "stage13_calls": plan["dgemm_calls"],
        "stage13_slice_bits": plan["slice_bits"],
        "stage13_slices": plan["slices"],
    }


def _list_gemm(left, right):
    m = len(left)
    k = len(left[0])
    n = len(right[0])
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            s = 0
            for t in range(k):
                s += left[i][t] * right[t][j]
            row.append(s)
        out.append(row)
    return out


def _elapsed_ns(t0):
    dt = int((time.perf_counter() - t0) * 1_000_000_000)
    return dt if dt > 0 else 1


def ozaki_fused_gemm_int(left, right, bits, slices):
    """Concatenation schedule of ozaki_fused_gemm, summed in Python int."""
    mask = (1 << bits) - 1
    k = len(left[0])
    if 2 * k * mask * mask > (1 << 53):
        raise ValueError("fused slice dot does not fit in binary64")

    def slices_of(mat):
        parts = []
        for i in range(slices):
            shift = i * bits
            digit = []
            for row in mat:
                out_row = []
                for v in row:
                    v = int(v)
                    neg = v < 0
                    mag = -v if neg else v
                    d = (mag >> shift) & mask
                    out_row.append(-d if neg else d)
                digit.append(out_row)
            parts.append(digit)
        return parts

    left_s = slices_of(left)
    right_s = slices_of(right)
    m = len(left)
    n = len(right[0])
    acc = [[0 for _ in range(n)] for _ in range(m)]
    calls = 0
    t0 = time.perf_counter()
    partials = []
    for i in range(slices):
        partials.append((i + i, _list_gemm(left_s[i], right_s[i])))
        calls += 1
        for j in range(i + 1, slices):
            merged_left = [ra + rb for ra, rb in zip(left_s[i], left_s[j])]
            merged_right = right_s[j] + right_s[i]
            partials.append((i + j, _list_gemm(merged_left, merged_right)))
            calls += 1
    seconds_ns = _elapsed_ns(t0)
    for shift, block in partials:
        scale = 1 << (bits * shift)
        for i in range(m):
            for j in range(n):
                acc[i][j] += block[i][j] * scale
    return acc, calls, seconds_ns


def _matrix_from_lcg(rows, cols, lo, hi, seed):
    vals = lcg_entries(seed, rows * cols, lo, hi)
    out = []
    t = 0
    for _i in range(rows):
        out.append(vals[t:t + cols])
        t += cols
    return out


def _benchmark_pure_int():
    """Same receipt as the NumPy bench, with the concatenation schedule in int."""
    bits = 17
    slices = 6
    m = n = 4
    k = 32
    cap = (1 << (bits * slices - 1)) - 1
    left = _matrix_from_lcg(m, k, -1_000_000, 1_000_000, 7)
    right = _matrix_from_lcg(k, n, -1_000_000, 1_000_000, 11)
    for row in left + right:
        for v in row:
            if abs(v) > cap:
                raise RuntimeError("sample exceeds slice width")
    got, calls, small_ns = ozaki_fused_gemm_int(left, right, bits, slices)
    oracle = _list_gemm(left, right)
    ozaki_errors = 0
    for i in range(m):
        for j in range(n):
            if got[i][j] != oracle[i][j]:
                ozaki_errors += 1
    tn = 8
    tk = 32
    wide_left = _matrix_from_lcg(tn, tk, 0, (1 << bits) - 1, 19)
    wide_right = _matrix_from_lcg(tk, tn, 0, (1 << bits) - 1, 23)
    wide_got, timed_calls, ozaki_ns = ozaki_fused_gemm_int(wide_left, wide_right, bits, slices)
    corner_errors = 0
    for i, j in ((0, 0), (0, tn - 1), (tn - 1, 0), (3, 5)):
        s = 0
        for t in range(tk):
            s += wide_left[i][t] * wide_right[t][j]
        if wide_got[i][j] != s:
            corner_errors += 1
    vn = 8
    vk = 16
    a = _matrix_from_lcg(vn, vk, -20, 20, 29)
    b = _matrix_from_lcg(vk, vn, -20, 20, 31)
    a64 = _matrix_from_lcg(2 * vn, 2 * vk, -20, 20, 37)
    b64 = _matrix_from_lcg(2 * vk, 2 * vn, -20, 20, 41)
    t0 = time.perf_counter()
    for _ in range(16):
        _list_gemm(a, b)
    naive_ns = _elapsed_ns(t0)
    t0 = time.perf_counter()
    _list_gemm(a64, b64)
    m2_ns = _elapsed_ns(t0)
    plan = ozaki_plan(152642, 102, True)
    return {
        "ozaki_backend": 0,
        "ozaki_small_calls": calls,
        "ozaki_small_errors": ozaki_errors,
        "ozaki_small_ns": small_ns,
        "ozaki_timed_calls": timed_calls,
        "ozaki_timed_n": tn,
        "ozaki_timed_k": tk,
        "ozaki_timed_ns": ozaki_ns,
        "ozaki_corner_errors": corner_errors,
        "naive16_proxy_ns": naive_ns,
        "m2_proxy_ns": m2_ns,
        "proxy_n": vn,
        "proxy_k": vk,
        "stage13_calls": plan["dgemm_calls"],
        "stage13_slice_bits": plan["slice_bits"],
        "stage13_slices": plan["slices"],
    }


def benchmark_ozaki_integer():
    """Concatenation schedule in Python int. Does not import NumPy."""
    return _benchmark_pure_int()


def benchmark_ozaki_vs_quaternion():
    """NumPy FP64 bench when NumPy imports, otherwise the pure integer schedule."""
    try:
        import numpy  # noqa: F401
    except ModuleNotFoundError:
        return _benchmark_pure_int()
    receipt = _benchmark_numpy()
    receipt["ozaki_backend"] = 1
    return receipt


def main():
    exact = self_test_exact()
    if exact["bit_errors"] != 0:
        raise SystemExit("bit errors %s" % exact)
    print("QUAT_RNS_ENGINE_EXACT_PASS", exact["odd_primes"], exact["bit_errors"])


if __name__ == "__main__":
    main()
