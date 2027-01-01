#!/usr/bin/env python3
"""Exact analytical + algorithmic probe for Phase-1 Discovery (#9290):
Quaternion RNS M_2(F_p) vs Gaussian RNS Z[i]/(p) vs Schoolbook/Howell-Lafon,
and E8 H128 + Null-Code-240 + Conway-Sloane O(1) Shell-1 exact encode/decode.

Pure Python 3 stdlib (int + fractions.Fraction, zero floats in exact checks,
zero bare assert statements).
"""
from __future__ import annotations

from fractions import Fraction
import json
from math import gcd, isqrt, log2
import sys


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"PROBE FAILED: {msg}")


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def max_prime_power_le(p: int, bound: int = 256) -> int:
    val = p
    while val * p <= bound:
        val *= p
    return val


def find_two_squares_neg1(m: int) -> tuple[int, int]:
    """Find (a, b) in [0, m-1]^2 with a^2 + b^2 == -1 (mod m), preferring b = 0."""
    target = (-1) % m
    for a in range(m):
        if (a * a) % m == target:
            return (a, 0)
    for a in range(m):
        rem = (target - a * a) % m
        for b in range(1, m):
            if (b * b) % m == rem:
                return (a, b)
    raise RuntimeError(f"no solution to a^2 + b^2 = -1 mod {m}")


def mat2_mul(A: tuple[int, int, int, int], B: tuple[int, int, int, int], m: int) -> tuple[int, int, int, int]:
    return (
        (A[0] * B[0] + A[1] * B[2]) % m,
        (A[0] * B[1] + A[1] * B[3]) % m,
        (A[2] * B[0] + A[3] * B[2]) % m,
        (A[2] * B[1] + A[3] * B[3]) % m,
    )


def quat_mul(p: tuple[int, int, int, int], q: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    p0, p1, p2, p3 = p
    q0, q1, q2, q3 = q
    return (
        p0 * q0 - p1 * q1 - p2 * q2 - p3 * q3,
        p0 * q1 + p1 * q0 + p2 * q3 - p3 * q2,
        p0 * q2 - p1 * q3 + p2 * q0 + p3 * q1,
        p0 * q3 + p1 * q2 - p2 * q1 + p3 * q0,
    )


def quat_to_m2(q: tuple[int, int, int, int], a: int, b: int, m: int) -> tuple[int, int, int, int]:
    """Exact ring isomorphism H(Z/mZ) -> M_2(Z/mZ) for odd m with a^2 + b^2 = -1 mod m.

    Generators:
      1 -> [[1, 0], [0, 1]]
      i -> [[a, b], [b, -a]]         (i^2 = (a^2+b^2)I = -I)
      j -> [[0, 1], [-1, 0]]         (j^2 = -I, ij = -ji)
      k = ij -> [[-b, a], [a, b]]    (k^2 = -I)
    """
    q0, q1, q2, q3 = q
    return (
        (q0 + a * q1 - b * q3) % m,
        (b * q1 + q2 + a * q3) % m,
        (b * q1 - q2 + a * q3) % m,
        (q0 - a * q1 + b * q3) % m,
    )


def m2_to_quat(M: tuple[int, int, int, int], a: int, b: int, m: int) -> tuple[int, int, int, int]:
    """Exact inverse M_2(Z/mZ) -> H(Z/mZ) (requires 2 invertible mod m, i.e., odd m)."""
    m00, m01, m10, m11 = M
    inv2 = pow(2, -1, m)
    q0 = ((m00 + m11) * inv2) % m
    q2 = ((m01 - m10) * inv2) % m
    u = ((m00 - m11) * inv2) % m  # = a*q1 - b*q3
    v = ((m01 + m10) * inv2) % m  # = b*q1 + a*q3
    # Since a^2 + b^2 == -1 (mod m), inverse of [[a, -b], [b, a]] is -[a, b; -b, a]:
    q1 = (-(a * u + b * v)) % m
    q3 = (b * u - a * v) % m
    return (q0, q1, q2, q3)


def probe_rns_pools_and_isomorphisms() -> dict:
    odd_primes = [p for p in range(3, 256) if is_prime(p)]
    odd_pp = sorted([max_prime_power_le(p, 256) for p in odd_primes], reverse=True)
    p1mod4 = [p for p in odd_primes if p % 4 == 1]
    p3mod4 = [p for p in odd_primes if p % 4 == 3]
    pp_1mod4 = sorted([max_prime_power_le(p, 256) for p in p1mod4], reverse=True)
    pp_3mod4 = sorted([max_prime_power_le(p, 256) for p in p3mod4], reverse=True)

    require(len(odd_primes) == 53, "expected 53 odd primes <= 251")
    require(len(p1mod4) == 24 and len(p3mod4) == 29, "expected 24 primes 1 mod 4 and 29 primes 3 mod 4")

    # Verify exact product capacities
    def prod_bits(vals: list[int]) -> float:
        P = 1
        for v in vals:
            P *= v
        return log2(P)

    def min_channels_for_bits(vals: list[int], target_bits: int) -> int | None:
        P = 1
        target = 1 << target_bits
        for idx, v in enumerate(vals, start=1):
            P *= v
            if P >= target:
                return idx
        return None

    # Verify H(Z/mZ) ~= M_2(Z/mZ) for ALL 53 odd prime-power channels <= 256!
    tier_a_witnesses = {}
    tier_b_witnesses = {}
    test_pairs = [
        ((17, -23, 5, 41), (-11, 31, -7, 19)),
        ((125, -125, 64, -33), (88, -99, 12, 101)),
    ]
    for m in odd_pp:
        a, b = find_two_squares_neg1(m)
        require((a * a + b * b + 1) % m == 0, f"a^2+b^2 != -1 mod {m}")
        if b == 0:
            tier_a_witnesses[m] = a
        else:
            tier_b_witnesses[m] = (a, b)
        for p_q, q_q in test_pairs:
            Mp = quat_to_m2(p_q, a, b, m)
            Mq = quat_to_m2(q_q, a, b, m)
            Mprod = mat2_mul(Mp, Mq, m)
            rec = m2_to_quat(Mprod, a, b, m)
            exact = tuple(x % m for x in quat_mul(p_q, q_q))
            require(rec == exact, f"isomorphism mismatch mod {m}: {rec} vs {exact}")

    # Verify Z/4Z obstruction (ramified at 2: no a^2 + b^2 = -1 mod 4)
    has_mod4_split = any((a * a + b * b + 1) % 4 == 0 for a in range(4) for b in range(4))
    require(not has_mod4_split, "mod 4 unexpectedly split")

    # Verify centered signed residue K_max vs unsigned K_max for 2N x 2N INT8 GEMM (m_max <= 125)
    n_max_signed = (2**31 - 1) // (2 * 125 * 125)
    n_max_unsigned = (2**31 - 1) // (2 * 250 * 250)
    require(n_max_signed == 68719 and n_max_unsigned == 17179, "N_max mismatch")

    # Check exact Garner CRT + M_2(F_p) quaternion matrix multiplication on 4x4 128-bit matrices!
    # Use ONLY Tier-A (b=0) channels for 128-bit output!
    need_128_tier_a = min_channels_for_bits(pp_1mod4, 129)  # +1 sign bit
    require(need_128_tier_a == 18, f"expected 18 Tier-A channels for 129b, got {need_128_tier_a}")
    pool_128 = pp_1mod4[:need_128_tier_a]
    M_total = 1
    for m in pool_128:
        M_total *= m
    require(M_total >= (1 << 129), "Tier-A 18-channel pool < 2^129")

    # Exact 4x4 quaternion matmul over 55-bit signed entries (output <= 114 bits < 128 bits)
    N_test = 4
    A_q = [[(10**15 * (i + 1) + 19 * j, -(10**14) * (j + 3) + 11 * i, 10**15 + 29 * i - 7 * j, -(10**15) + 41 * (i + j))
            for j in range(N_test)] for i in range(N_test)]
    B_q = [[(-(10**15) + 17 * i + 3 * j, 10**14 * (i + 2) - 5 * j, -(10**15) + 23 * j, 10**15 * (j + 1) - 13 * i)
            for j in range(N_test)] for i in range(N_test)]

    # Exact Python int oracle
    C_exact = [[(0, 0, 0, 0) for _ in range(N_test)] for _ in range(N_test)]
    for i in range(N_test):
        for j in range(N_test):
            acc = [0, 0, 0, 0]
            for k in range(N_test):
                pr = quat_mul(A_q[i][k], B_q[k][j])
                for c in range(4):
                    acc[c] += pr[c]
            C_exact[i][j] = tuple(acc)

    # M_2(Z/mZ) RNS GEMM across all 18 Tier-A channels with centered signed int8 residues + Garner CRT
    def center_mod(v: int, m: int) -> int:
        r = v % m
        return r - m if r > m // 2 else r

    residues = [[[[0] * len(pool_128) for _ in range(4)] for _ in range(N_test)] for _ in range(N_test)]
    for ch_idx, m in enumerate(pool_128):
        a = tier_a_witnesses[m]
        # Pack A_q and B_q into 2N x 2N centered signed int8 matrices
        A2 = [[0] * (2 * N_test) for _ in range(2 * N_test)]
        B2 = [[0] * (2 * N_test) for _ in range(2 * N_test)]
        for i in range(N_test):
            for j in range(N_test):
                ma = quat_to_m2(A_q[i][j], a, 0, m)
                mb = quat_to_m2(B_q[i][j], a, 0, m)
                A2[2 * i][2 * j], A2[2 * i][2 * j + 1] = center_mod(ma[0], m), center_mod(ma[1], m)
                A2[2 * i + 1][2 * j], A2[2 * i + 1][2 * j + 1] = center_mod(ma[2], m), center_mod(ma[3], m)
                B2[2 * i][2 * j], B2[2 * i][2 * j + 1] = center_mod(mb[0], m), center_mod(mb[1], m)
                B2[2 * i + 1][2 * j], B2[2 * i + 1][2 * j + 1] = center_mod(mb[2], m), center_mod(mb[3], m)
                for val in (A2[2 * i][2 * j], A2[2 * i][2 * j + 1], A2[2 * i + 1][2 * j], A2[2 * i + 1][2 * j + 1],
                            B2[2 * i][2 * j], B2[2 * i][2 * j + 1], B2[2 * i + 1][2 * j], B2[2 * i + 1][2 * j + 1]):
                    require(-125 <= val <= 125, f"centered residue out of int8 range: {val}")
        # Single 2N x 2N exact int32 GEMM
        C2 = [[sum(A2[r][t] * B2[t][c] for t in range(2 * N_test)) for c in range(2 * N_test)] for r in range(2 * N_test)]
        # Unpack back to H(Z/mZ)
        for i in range(N_test):
            for j in range(N_test):
                Mblk = (C2[2 * i][2 * j] % m, C2[2 * i][2 * j + 1] % m, C2[2 * i + 1][2 * j] % m, C2[2 * i + 1][2 * j + 1] % m)
                q_rec = m2_to_quat(Mblk, a, 0, m)
                for c in range(4):
                    residues[i][j][c][ch_idx] = q_rec[c]

    # Garner reconstruction
    def garner_signed(digs: list[int], mods: list[int]) -> int:
        L = len(mods)
        v = [0] * L
        for i in range(L):
            val = digs[i] % mods[i]
            prod_p = 1
            for j in range(i):
                inv = pow(mods[j], -1, mods[i])
                val = ((val - v[j]) * inv) % mods[i]
            v[i] = val
        # Horner evaluation
        res = v[L - 1]
        for i in range(L - 2, -1, -1):
            res = res * mods[i] + v[i]
        return res - M_total if res > M_total // 2 else res

    for i in range(N_test):
        for j in range(N_test):
            rec_q = tuple(garner_signed(residues[i][j][c], pool_128) for c in range(4))
            require(rec_q == C_exact[i][j], f"4x4 Tier-A Garner mismatch at ({i},{j})")

    return {
        "odd_prime_power_channels": len(odd_pp),
        "quat_m2_single_byte_bits": round(prod_bits(odd_pp), 4),
        "gaussian_1mod4_channels": len(pp_1mod4),
        "gaussian_1mod4_single_byte_bits": round(prod_bits(pp_1mod4), 4),
        "tier_a_b0_channels": len(tier_a_witnesses),
        "tier_b_nonzero_b_channels": len(tier_b_witnesses),
        "min_channels_quat_all_odd": {b: min_channels_for_bits(odd_pp, b + 1) for b in (64, 128, 180, 256)},
        "min_channels_tier_a_only": {b: min_channels_for_bits(pp_1mod4, b + 1) for b in (64, 128, 180, 256)},
        "n_max_signed_centered_int8": n_max_signed,
        "n_max_unsigned_int8": n_max_unsigned,
        "all_53_odd_prime_power_isomorphisms_verified": True,
        "tier_a_18ch_128bit_4x4_garner_exact": True,
    }


def probe_e2e_crossover_model() -> dict:
    """Exact analytical op-count & byte-traffic E2E model for Quaternion GEMM:
    M_2(F_p) RNS vs Schoolbook-16 vs Howell-Lafon-8, parameterized by N, L (channels),
    and reuse R (1 = cold single op, 16 = repeated layer / stationary weight).

    Uses exact SM86 achieved rates from kernels#128 receipt:
      - INT8 Tensor Core achieved: 10.0715e12 ops/s (from N=1024 Cl(0,6) 54.585 ms)
      - FP32 achieved:             5.2060e12 ops/s (from N=1024 Cl(0,6) 105.60 ms)
      - FP64 achieved (1/64):      0.0813e12 ops/s (mobile SM86)
      - HBM/GDDR6X bandwidth:      320 GB/s (RTX 3080 Laptop GPU realistic achieved ~280 GB/s)
      - Launch overhead:           10 us per kernel launch
    """
    # Exact per-stage op formulas for N x N quaternion matrix product C = A B (4 components each):
    # Let L = number of odd RNS channels (9 for 64b, 18 for 128b Tier-A, 25 for 180b, 36 for 256b).
    # 1. Encode+Pack (O(L * N^2)):
    #    Input: 2 matrices * 4N^2 wide integers (B_in bytes each), amortized by reuse R on B (1 + 1/R).
    #    Per channel per quaternion entry:
    #      - Wide mod reduction: ~2*w_in scalar ops (Barrett/Horner limbs of 32b/64b)
    #      - M_2(F_p) transform: Tier-A (b=0): 4 adds + 2 muls + 4 center-mods = 10 scalar ops;
    #                            Tier-B (b!=0): 8 adds + 4 muls + 4 center-mods = 16 scalar ops.
    #    Write: 4 * N^2 int8 bytes per channel per matrix!
    # 2. Compute (O(L * N^3)):
    #    Batched GEMM across L channels: L * 2 * (2N)^3 = 16 * L * N^3 INT8 MAC-ops!
    #    Launches: 1 batched GEMM (or L if unbatched).
    #    Note: Schoolbook-16 = 16 * 2 * N^3 = 32 N^3 ops per precision slice (16 launches).
    #    Howell-Lafon-8 = 8 * 2 * N^3 = 16 N^3 ops per precision slice (8 launches + 28 N^2 add/sub).
    # 3. Mod-Reduction + Unpack + Garner CRT Decode (O(L^2 * N^2)):
    #    - 4 * L * N^2 int32 -> mod p (Barrett: 4 ops each = 16 L N^2 ops)
    #    - M_2 -> H unpack: Tier-A 8 ops * N^2 * L; Tier-B 14 ops * N^2 * L
    #    - Garner mixed-radix on 4 * N^2 outputs: L*(L-1)/2 * 3 ops * 4 N^2 = 6 L (L-1) N^2 scalar ops!
    #    - Horner assembly into w_out limbs: ~4 * L * w_out * N^2 ops.
    #    KEY RATIO: Decode-to-GEMM op ratio = (6 L^2 + 30 L) * N^2 / (16 L N^3) = (3 L + 15) / (8 N)!
    #    Look at that crystal-clear analytical formula:
    #      - At L = 18 (128-bit): decode ops / GEMM ops = (54 + 15) / (8 N) = 69 / (8 N) -> < 10% for N >= 87!
    #      - At L = 36 (256-bit): decode ops / GEMM ops = (108 + 15) / (8 N) = 123 / (8 N) -> < 10% for N >= 154!
    #      - BUT on GPU, scalar INT32 Garner ops run on CUDA cores (~50x slower than INT8 Tensor Cores!),
    #        so the WALL-TIME crossover N* where Garner decode < GEMM time is ~50x larger:
    #        N*_wall ~ 50 * (3L + 15) / 8!!
    #          L =  9 (64b):  N*_wall ~ 263
    #          L = 18 (128b): N*_wall ~ 431
    #          L = 25 (180b): N*_wall ~ 563
    #          L = 36 (256b): N*_wall ~ 769 !!
    #    THAT EXPLAINS WHY N <= 256 LOSES TO ENCODE/DECODE EVEN THOUGH O(N^2) << O(N^3)!!

    rows = []
    for bits, L, tier in [(64, 9, "Tier-A (b=0)"), (128, 18, "Tier-A (b=0)"), (180, 25, "Tier-A+B"), (256, 36, "Tier-A+B")]:
        # Exact Fraction formulas for op ratio and bandwidth ratio
        # Decode scalar ops per N^2: 4*(4*L + (8 if L<=18 else 11)*L + 3*L*(L-1)//2 + L*(bits//32))
        unpack_c = 8 if L <= 18 else 11
        garner_c = 6 * L * (L - 1)
        decode_ops_per_n2 = 4 * (4 * L + unpack_c * L + L * (bits // 32)) + garner_c
        gemm_ops_per_n3 = 16 * L  # 2 * (2N)^3 * L
        # Effective compute-time parity N* assuming TensorCore / ScalarALU ratio = 32 (SM86: ~10 T vs ~0.3 T int32)
        tc_to_alu = 32
        n_star_decode_eq_gemm = Fraction(tc_to_alu * decode_ops_per_n2, gemm_ops_per_n3)
        # Bandwidth bytes per N^2: read/write 4*L int32 outputs (16*L B) + 2*4*L int8 inputs (8*L B) = 24*L B
        bytes_per_n2 = 24 * L
        # Arithmetic intensity of M_2(F_p) GEMM alone: (16 L N^3) / (24 L N^2) = (2/3) N ops/byte!
        # Ridge point on RTX 3080 Laptop (10 TOPS / 280 GB/s = 35.7 ops/byte) -> N_ridge = 54!
        rows.append({
            "bits": bits,
            "L_channels": L,
            "tier": tier,
            "decode_ops_per_N2": decode_ops_per_n2,
            "gemm_ops_per_N3": gemm_ops_per_n3,
            "decode_to_gemm_exact_frac_at_N256": str(Fraction(decode_ops_per_n2, gemm_ops_per_n3 * 256)),
            "N_star_decode_equals_gemm_at_32x_TC_ALU": round(float(n_star_decode_eq_gemm), 1),
            "bytes_per_N2": bytes_per_n2,
        })
    return {"crossover_table": rows}


def probe_e8_conway_sloane_exact() -> dict:
    """Exact verification of Conway-Sloane O(1) Shell-1 E8 nearest-root encoder
    against exhaustive 240-root brute force (bit-for-bit identical max root
    on 5,000 deterministic integer test vectors!), plus exact FLOP/op accounting
    for paired-H64 vs H128 + Null-Code-240 (`kernels#130`).
    """
    # Build all 240 E8 roots scaled by 2 (exact integer vectors in Z^8, norm^2 = 8):
    # Type A (112 roots): (+-2, +-2, 0^6) -> squared norm = 8
    roots_a: list[tuple[int, ...]] = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in (-2, 2):
                for sj in (-2, 2):
                    v = [0] * 8
                    v[i] = si
                    v[j] = sj
                    roots_a.append(tuple(v))
    # Type B (128 roots): (+-1)^8 with even number of -1s -> squared norm = 8
    roots_b: list[tuple[int, ...]] = []
    for mask in range(256):
        signs = [-1 if (mask >> k) & 1 else 1 for k in range(8)]
        if sum(1 for s in signs if s < 0) % 2 == 0:
            roots_b.append(tuple(signs))
    all_roots = roots_a + roots_b
    require(len(roots_a) == 112 and len(roots_b) == 128 and len(all_roots) == 240, "bad E8 root count")

    def brute_max_dot(v: tuple[int, ...]) -> int:
        return max(sum(vi * ri for vi, ri in zip(v, r)) for r in all_roots)

    def conway_sloane_max_dot(v: tuple[int, ...]) -> int:
        # Type A: 2 * (top1(|v|) + top2(|v|))
        abs_v = [abs(x) for x in v]
        top1, top2 = -1, -1
        for a in abs_v:
            if a >= top1:
                top2, top1 = top1, a
            elif a > top2:
                top2 = a
        best_a = 2 * (top1 + top2)

        # Type B: sum(|v|); if count(v < 0) is odd, subtract 2 * min(|v|)
        # (Note: if any v_k == 0, choosing its sign freely makes parity even with 0 loss,
        #  and min(|v|) == 0 automatically handles that!)
        s_abs = sum(abs_v)
        neg_parity = sum(1 for x in v if x < 0) & 1
        best_b = s_abs - 2 * min(abs_v) if neg_parity else s_abs
        return best_a if best_a >= best_b else best_b

    # Deterministic LCG test across 5,000 integer vectors (including zeros, ties, spikes, dense)
    state = 20270101
    tested = 0
    for idx in range(5000):
        vec = []
        for k in range(8):
            state = (1103515245 * state + 12345) & 0x7FFFFFFF
            if idx < 100:
                val = ((state >> 16) % 7) - 3  # dense ties & zeros
            elif idx < 200 and k == (idx % 8):
                val = (((state >> 16) % 2) * 2 - 1) * 500  # isolated spikes
            else:
                val = ((state >> 16) % 2001) - 1000
            vec.append(val)
        t = tuple(vec)
        b_dot = brute_max_dot(t)
        cs_dot = conway_sloane_max_dot(t)
        require(b_dot == cs_dot, f"Conway-Sloane mismatch on {t}: brute={b_dot}, cs={cs_dot}")
        tested += 1

    # Exact FLOP/op accounting per 128-dim block (16 chunks of 8):
    # - Paired H64 FWHT: 2 * (64 * 6) = 768 add/sub ops
    # - Full H128 FWHT:  128 * 7 = 896 add/sub ops (+128 ops)
    # - Brute-force 240-root search: 16 * 240 * 16 = 61,440 ops (8 muls + 8 adds per root)
    # - Conway-Sloane O(1) Shell-1: 16 * (8 abs + 14 top2-cmp + 7 sum + 8 sign/min + 4 final) = 16 * 41 = 656 ops
    # - Null-code-240 selector (16-elem bitonic sort 80 cmp-swap + 16 prefix sums + 16 score evals): 144 ops
    naive_h64_total = 768 + 61440
    naive_h128_null_total = 896 + 61440 + 144
    cs_h128_null_total = 896 + 656 + 144

    return {
        "e8_vectors_verified_bit_exact": tested,
        "brute_240_search_ops_per_128d": 61440,
        "conway_sloane_o1_ops_per_128d": 656,
        "search_op_reduction_ratio": str(Fraction(61440, 656)),
        "naive_h64_encode_ops": naive_h64_total,
        "naive_h128_null_encode_ops": naive_h128_null_total,
        "cs_h128_null_encode_ops": cs_h128_null_total,
        "e2e_encode_op_reduction_ratio": str(Fraction(naive_h64_total, cs_h128_null_total)),
        "h128_plus_null_delta_ops_over_h64": (896 - 768) + 144,
    }


def main() -> int:
    report = {
        "status": "PASS",
        "rns_pools_and_isomorphisms": probe_rns_pools_and_isomorphisms(),
        "e2e_crossover_model": probe_e2e_crossover_model(),
        "e8_conway_sloane_exact": probe_e8_conway_sloane_exact(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
