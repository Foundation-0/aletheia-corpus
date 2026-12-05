#!/usr/bin/env python3
"""Independent $0 CPU Verification for Portal Family P435.

Verifies exact mathematical, formal-verification, and systems invariants across
the 8-portal verified machine code / Lean-faster-than-Rust / anti-cryptoslop /
Verina-Aqueduct / lemma cluster:

  Oracle A: Fiat-Crypto multi-limb field arithmetic (P-256 4x64-bit, Curve25519
            5x51-bit unsaturated carry bounds) + DetReduce-Core int64 Q_safe
            non-overflow + 2-limb 127-bit signed exact accumulator (add.cc/addc).
  Oracle B: 6-class Anti-Cryptoslop & Anti-Vacuity verifier suite (S1 omega/FM
            arithmetic hypothesis contradiction, S2 Djinn relational unambiguity,
            S3 Lean 4.36 Environment compiler-override/spec-origin/empty-surface,
            S5 Fortuna-laboratories/lemma Issue #14 CUDA-lifter soundness bugs,
            S6 Intel DOIT ISA allowlist + typed DIT capability enforcement).
  Oracle C: Lean 4 FBIP reference-count aliasing copy-cliff exact model
            (kim-em/lean-zip copy_within_ffi.c O(k^2) vs O(k) byte count).
  Oracle D: Live Pure-Init Lean 4.36.0 kernel replay (0 Mathlib, 0 sorry,
            0 Classical.choice, 0 bv_decide) proving PR #6306 vacuity witness,
            Djinn unambiguity, DetReduce Q_safe bound, and 2-limb carry exactness.
  Oracle E: License-first quarantine audit (11 permissive + 1 null-quarantined),
            Fortuna-laboratories/lemma P419->P435 delta verification, SOP-19
            interposition check, and 10 domain-valid R5 negative controls.

Governance invariants:
  - STRICT CPU-only (CUDA_VISIBLE_DEVICES=""), WEIGHTS=0, pure Python 3 stdlib.
  - Zero floats on exact checks (int & Fraction only).
  - Zero bare `assert` statements (explicit `require_ok` raising `VerifyError`).
  - Zero host-path literals; 100% deterministic 3x `-I` bit-exact output
    (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""


class VerifyError(RuntimeError):
    """Named fail-closed verification error (replaces bare asserts)."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifyError(code, message)


# ---------------------------------------------------------------------------
# Strict JSON Canonicalization & Hashing (probe.md R1-R7)
# ---------------------------------------------------------------------------

def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerifyError("JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _strict_parse_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise VerifyError("JSON_NONFINITE_FLOAT", f"Non-finite float token: {token!r}")
    if val == 0.0 and any(ch in token for ch in "123456789"):
        raise VerifyError("JSON_FLOAT_UNDERFLOW", f"Float underflow token: {token!r}")
    return val


def strict_json_loads(text: str) -> Any:
    if "\r" in text:
        raise VerifyError("JSON_CR_PRESENT", "CR byte found in JSON input")
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_dup_keys,
            parse_float=_strict_parse_float,
            parse_constant=lambda c: (_ for _ in ()).throw(
                VerifyError("JSON_BAD_CONSTANT", f"Forbidden JSON constant: {c!r}")
            ),
        )
    except VerifyError:
        raise
    except (ValueError, TypeError) as exc:
        raise VerifyError("JSON_PARSE_ERROR", str(exc)) from exc


def strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, float):
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if isinstance(a, dict):
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    return bool(a == b)


def canonical_json_bytes(obj: Any) -> bytes:
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)
    return (text + "\n").encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


# ---------------------------------------------------------------------------
# Oracle A: Fiat-Crypto Multi-Limb Arithmetic + DetReduce-Core Q_safe & 2-Limb
# ---------------------------------------------------------------------------

P256_MODULUS: int = (1 << 256) - (1 << 224) + (1 << 192) + (1 << 96) - 1
CURVE25519_MODULUS: int = (1 << 255) - 19
MASK_64: int = (1 << 64) - 1
MASK_51: int = (1 << 51) - 1
INT64_MIN: int = -(1 << 63)
INT64_MAX: int = (1 << 63) - 1
INT64_SAFE_CAP: int = 1 << 62
INT127_SAFE_CAP: int = 1 << 126


def fe_eval_u64x4(limbs: tuple[int, int, int, int]) -> int:
    """Exact Fiat-Crypto / percisely.xyz 4x64-bit limb evaluation."""
    require_ok(len(limbs) == 4, "LIMB_COUNT", "Expected 4 limbs for P-256")
    total = 0
    for i, limb in enumerate(limbs):
        require_ok(type(limb) is int, "LIMB_TYPE", f"Limb {i} must be int")
        require_ok(0 <= limb < (1 << 64), "LIMB_OVERFLOW", f"Limb {i} out of [0, 2^64): {limb}")
        total += limb << (64 * i)
    return total


def fe_encode_u64x4(val: int) -> tuple[int, int, int, int]:
    require_ok(type(val) is int and 0 <= val < (1 << 256), "VAL_RANGE", "Value out of [0, 2^256)")
    return (
        val & MASK_64,
        (val >> 64) & MASK_64,
        (val >> 128) & MASK_64,
        (val >> 192) & MASK_64,
    )


def p256_modinv_checked(a_limbs: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Exact modular inversion satisfying percisely.xyz/fiat-crypto `inverse_correct`."""
    a = fe_eval_u64x4(a_limbs)
    require_ok(0 < a < P256_MODULUS, "P256_DOMAIN", "Input must satisfy 0 < fe_eval a < p")
    inv = pow(a, P256_MODULUS - 2, P256_MODULUS)
    out = fe_encode_u64x4(inv)
    ev_out = fe_eval_u64x4(out)
    require_ok(0 <= ev_out < P256_MODULUS, "P256_INV_RANGE", "Inverse out of range")
    require_ok((a * ev_out) % P256_MODULUS == 1, "P256_INV_EQ", "a * inv != 1 mod p")
    return out


def fe_eval_25519_5x51(limbs: tuple[int, int, int, int, int]) -> int:
    """Exact Curve25519 5x51-bit unsaturated radix-2^51 Fiat-Crypto evaluation."""
    require_ok(len(limbs) == 5, "LIMB_COUNT_25519", "Expected 5 limbs")
    total = 0
    for i, limb in enumerate(limbs):
        require_ok(type(limb) is int, "LIMB_TYPE_25519", f"Limb {i} must be int")
        require_ok(0 <= limb < (1 << 52), "LIMB_BOUND_25519", f"Limb {i} exceeds 52-bit unsaturated cap")
        total += limb << (51 * i)
    return total


def fe_encode_25519_5x51(val: int) -> tuple[int, int, int, int, int]:
    v = val % CURVE25519_MODULUS
    return tuple((v >> (51 * i)) & MASK_51 for i in range(5))  # type: ignore[return-value]


def fe_mul_25519_5x51_carry(
    a: tuple[int, int, int, int, int],
    b: tuple[int, int, int, int, int],
) -> tuple[tuple[int, int, int, int, int], int]:
    """Fiat-Crypto style schoolbook + 19*carry reduction over 5x51-bit limbs.

    Returns (reduced_limbs, max_intermediate_product_bits) and enforces strict
    overflow bounds at every carry stage (matching Tacit/Fiat-Crypto limb proofs).
    """
    a0, a1, a2, a3, a4 = a
    b0, b1, b2, b3, b4 = b
    for idx, x in enumerate(a + b):
        require_ok(type(x) is int and 0 <= x < (1 << 52), "LIMB_PRECOND_25519", f"Input limb {idx} out of bound")
    b1_19, b2_19, b3_19, b4_19 = 19 * b1, 19 * b2, 19 * b3, 19 * b4
    t = [
        a0 * b0 + a1 * b4_19 + a2 * b3_19 + a3 * b2_19 + a4 * b1_19,
        a0 * b1 + a1 * b0 + a2 * b4_19 + a3 * b3_19 + a4 * b2_19,
        a0 * b2 + a1 * b1 + a2 * b0 + a3 * b4_19 + a4 * b3_19,
        a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * b4_19,
        a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0,
    ]
    max_bits = max(v.bit_length() for v in t)
    # 5x51-bit products with 19x folding fit strictly inside unsigned 128-bit!
    require_ok(max_bits <= 112, "LIMB_PROD_OVERFLOW", f"Intermediate 128-bit bound violated: {max_bits} bits")
    # Two-pass Fiat-Crypto carry chain
    c = t[0] >> 51
    r0 = t[0] & MASK_51
    t1 = t[1] + c
    c = t1 >> 51
    r1 = t1 & MASK_51
    t2 = t[2] + c
    c = t2 >> 51
    r2 = t2 & MASK_51
    t3 = t[3] + c
    c = t3 >> 51
    r3 = t3 & MASK_51
    t4 = t[4] + c
    c = t4 >> 51
    r4 = t4 & MASK_51
    r0 = r0 + c * 19
    c = r0 >> 51
    r0 = r0 & MASK_51
    r1 = r1 + c
    c = r1 >> 51
    r1 = r1 & MASK_51
    r2 = r2 + c
    out = (r0, r1, r2, r3, r4)
    for idx, x in enumerate(out):
        require_ok(0 <= x < (1 << 52), "LIMB_POSTCOND_25519", f"Post-carry limb {idx} out of bound")
    return out, max_bits


def safe_radix_shift_exact(max_term_abs_int: int, n_terms: int) -> int:
    """Pure-integer exact version of DetReduce-Core `Q_safe = 62 - ceil(log2 N) - e_max`."""
    require_ok(type(max_term_abs_int) is int and max_term_abs_int >= 0, "QSAFE_ARG", "Invalid max_term")
    require_ok(type(n_terms) is int and n_terms >= 1, "QSAFE_N", "Invalid n_terms")
    bits_n = (n_terms - 1).bit_length() if n_terms > 1 else 0
    if max_term_abs_int == 0:
        return 30
    e_max = max_term_abs_int.bit_length()  # max_term_abs_int < 2^e_max
    q_safe = 62 - bits_n - e_max
    return max(-60, min(52, q_safe))


def int64_checked_add(a: int, b: int) -> int:
    s = a + b
    if s < INT64_MIN or s > INT64_MAX:
        raise VerifyError("INT64_SIGNED_OVERFLOW", f"Signed int64 overflow: {a} + {b} = {s}")
    return s


def int64_tree_reduce_exact(values: list[int], n_splits: int) -> int:
    """Exact balanced binary-tree signed int64 reduction over arbitrary split counts."""
    require_ok(len(values) >= 1 and n_splits >= 1, "REDUCE_ARGS", "Empty reduction or bad split")
    chunk = max(1, (len(values) + n_splits - 1) // n_splits)
    partials: list[int] = []
    for start in range(0, len(values), chunk):
        layer = list(values[start : start + chunk])
        while len(layer) > 1:
            nxt: list[int] = []
            for i in range(0, len(layer), 2):
                if i + 1 < len(layer):
                    nxt.append(int64_checked_add(layer[i], layer[i + 1]))
                else:
                    nxt.append(layer[i])
            layer = nxt
        partials.append(layer[0])
    while len(partials) > 1:
        nxt = []
        for i in range(0, len(partials), 2):
            if i + 1 < len(partials):
                nxt.append(int64_checked_add(partials[i], partials[i + 1]))
            else:
                nxt.append(partials[i])
        partials = nxt
    return partials[0]


def two_limb_from_signed(x: int) -> tuple[int, int]:
    """Encode signed integer x in [-2^127, 2^127 - 1] as (hi: int64, lo: uint64) with hi*2^64 + lo = x."""
    require_ok(type(x) is int, "TWOLIMB_TYPE", "Must be int")
    lo = x & MASK_64
    hi = (x - lo) >> 64
    require_ok(INT64_MIN <= hi <= INT64_MAX, "TWOLIMB_OVERFLOW", f"hi out of int64: {hi}")
    require_ok(0 <= lo <= MASK_64, "TWOLIMB_LO_RANGE", f"lo out of uint64: {lo}")
    return (hi, lo)


def two_limb_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    """Exact PTX `add.cc.u64` + `addc.s64` 2-limb 127-bit signed addition."""
    a_hi, a_lo = a
    b_hi, b_lo = b
    lo_sum = a_lo + b_lo
    carry = lo_sum >> 64
    lo = lo_sum & MASK_64
    hi = a_hi + b_hi + carry
    if hi < INT64_MIN or hi > INT64_MAX:
        raise VerifyError("TWOLIMB_SIGNED_OVERFLOW", f"2-limb signed overflow: hi={hi}")
    return (hi, lo)


def two_limb_to_signed(limb: tuple[int, int]) -> int:
    return (limb[0] << 64) + limb[1]


def run_oracle_a() -> dict[str, Any]:
    # 1. P-256 4x64-bit modular inversion (Fiat-Crypto / percisely.xyz)
    p256_cases = [
        1,
        2,
        3,
        P256_MODULUS - 1,
        P256_MODULUS - 2,
        (1 << 64) - 1,
        (1 << 128) + 7,
        (1 << 192) - 13,
    ]
    # Deterministic LCG to add 24 full-width 256-bit elements
    state = 0xDEADBEEF12345678
    for _ in range(24):
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 256) - 1)
        val = (state % (P256_MODULUS - 1)) + 1
        p256_cases.append(val)
    for val in p256_cases:
        limbs = fe_encode_u64x4(val)
        inv_limbs = p256_modinv_checked(limbs)
        require_ok((fe_eval_u64x4(limbs) * fe_eval_u64x4(inv_limbs)) % P256_MODULUS == 1, "P256_CHECK", "Fail")

    # 2. Curve25519 5x51-bit Fiat-Crypto carry-chain multiplication + inversion
    c25519_max_bits = 0
    c_state = 0x13579BDF2468ACE0
    c25519_pairs = [
        (1, 1),
        (CURVE25519_MODULUS - 1, CURVE25519_MODULUS - 1),
        ((1 << 51) - 1, (1 << 51) - 1),
        (19, (1 << 254) + 17),
    ]
    for _ in range(28):
        c_state = (c_state * 6364136223846793005 + 1) & ((1 << 255) - 1)
        a_v = (c_state % (CURVE25519_MODULUS - 1)) + 1
        c_state = (c_state * 6364136223846793005 + 1) & ((1 << 255) - 1)
        b_v = (c_state % (CURVE25519_MODULUS - 1)) + 1
        c25519_pairs.append((a_v, b_v))
    for a_v, b_v in c25519_pairs:
        a_l = fe_encode_25519_5x51(a_v)
        b_l = fe_encode_25519_5x51(b_v)
        prod_l, mb = fe_mul_25519_5x51_carry(a_l, b_l)
        c25519_max_bits = max(c25519_max_bits, mb)
        require_ok(
            fe_eval_25519_5x51(prod_l) % CURVE25519_MODULUS == (a_v * b_v) % CURVE25519_MODULUS,
            "C25519_MUL_EQ",
            "Curve25519 5x51 carry multiplication mismatch",
        )
        inv_v = pow(a_v, CURVE25519_MODULUS - 2, CURVE25519_MODULUS)
        inv_l = fe_encode_25519_5x51(inv_v)
        id_l, _ = fe_mul_25519_5x51_carry(a_l, inv_l)
        require_ok(
            fe_eval_25519_5x51(id_l) % CURVE25519_MODULUS == 1,
            "C25519_INV_EQ",
            "Curve25519 5x51 modular inversion mismatch",
        )

    # 3. DetReduce-Core Q_safe vs naive Q=30 overflow + 2-limb 127-bit signed exactness
    naive_overflow_detected = False
    try:
        # Detonator 3: Q=30, N=2^20, |x|=2^13 => single chunk of 2^20 copies of 2^43 = 2^63 > INT64_MAX!
        # Simulate exact binary doubling in int64: 20 doublings of 2^43 hits 2^63 on step 20.
        acc = 1 << 43
        for _ in range(20):
            acc = int64_checked_add(acc, acc)
    except VerifyError as exc:
        require_ok(exc.code == "INT64_SIGNED_OVERFLOW", "DET3_WRONG_CODE", str(exc))
        naive_overflow_detected = True
    require_ok(naive_overflow_detected, "DET3_NOT_CAUGHT", "Expected Detonator 3 int64 overflow")

    q_safe_extreme = safe_radix_shift_exact(1 << 13, 1 << 20)
    # 2^13 has bit_length 14, N=2^20 has bits_n=20 => 62 - 20 - 14 = 28
    require_ok(q_safe_extreme == 28, "QSAFE_FORMULA", f"Expected Q_safe=28, got {q_safe_extreme}")
    worst_sum_qsafe = (1 << 20) * (1 << 13) * (1 << q_safe_extreme)
    require_ok(worst_sum_qsafe <= INT64_SAFE_CAP, "QSAFE_CAP", "Q_safe exceeded 2^62 cap")

    # Permutation & Split-K invariance for BOTH 1-limb int64 (Q_safe) AND 2-limb 127-bit (full Q=52!)
    # 64 deterministic terms with 1000x outliers (magnitudes up to 2^13 = 8192)
    base_terms: list[int] = []
    rng = 42424242
    for i in range(64):
        rng = (rng * 1103515245 + 12345) & 0x7FFFFFFF
        mag = (rng % 8192) if (i % 8 == 0) else (rng % 8)
        sgn = -1 if (rng & 1) else 1
        base_terms.append(sgn * mag)
    exact_ref = sum(base_terms)
    q_64 = safe_radix_shift_exact(8192, 64)  # 62 - 6 - 14 = 42
    require_ok(q_64 == 42, "QSAFE_64", f"Expected Q_safe=42, got {q_64}")

    scaled_1limb = [x << q_64 for x in base_terms]
    scaled_2limb = [two_limb_from_signed(x << 52) for x in base_terms]

    # Check across 6 split counts x 20 deterministic permutations
    perm_checks = 0
    for split_k in (1, 2, 4, 8, 16, 64):
        r1 = int64_tree_reduce_exact(scaled_1limb, split_k)
        require_ok(r1 == (exact_ref << q_64), "ONE_LIMB_SPLIT", f"Split {split_k} mismatch")
        # 2-limb reduction at full Q=52 (10 extra fractional bits over 1-limb Q=42; 24 extra at N=2^20!)
        acc2 = (0, 0)
        for item in scaled_2limb:
            acc2 = two_limb_add(acc2, item)
        require_ok(two_limb_to_signed(acc2) == (exact_ref << 52), "TWO_LIMB_SPLIT", "2-limb mismatch")
        perm_checks += 1

    # 20 deterministic Fisher-Yates permutations
    perm_rng = 987654321
    for _ in range(20):
        idx = list(range(len(base_terms)))
        for j in range(len(idx) - 1, 0, -1):
            perm_rng = (perm_rng * 1664525 + 1013904223) & 0xFFFFFFFF
            k = perm_rng % (j + 1)
            idx[j], idx[k] = idx[k], idx[j]
        p1 = [scaled_1limb[i] for i in idx]
        p2 = [scaled_2limb[i] for i in idx]
        require_ok(int64_tree_reduce_exact(p1, 8) == (exact_ref << q_64), "PERM_1LIMB", "1-limb perm drift")
        acc2 = (0, 0)
        for item in p2:
            acc2 = two_limb_add(acc2, item)
        require_ok(two_limb_to_signed(acc2) == (exact_ref << 52), "PERM_2LIMB", "2-limb perm drift")
        perm_checks += 1

    # Exact bit headroom of 2-limb at N=2^20, |x|=2^13, Q=52:
    worst_2limb_bits = ((1 << 20) * (1 << 13) * (1 << 52)).bit_length()
    require_ok(worst_2limb_bits < 127, "TWOLIMB_HEADROOM", "2-limb exceeded 127-bit signed range")

    return {
        "p256_4x64_inversions_verified": len(p256_cases),
        "curve25519_5x51_muls_and_invs_verified": len(c25519_pairs),
        "curve25519_max_intermediate_bits": c25519_max_bits,
        "detonator3_naive_Q30_overflow_reproduced": naive_overflow_detected,
        "detreduce_Q_safe_at_N2p20_X2p13": q_safe_extreme,
        "two_limb_full_Q52_worst_bits_at_N2p20_X2p13": worst_2limb_bits,
        "two_limb_precision_bits_recovered": 52 - q_safe_extreme,
        "split_and_permutation_exact_checks": perm_checks,
    }


# ---------------------------------------------------------------------------
# Oracle B: 6-Class Anti-Cryptoslop & Anti-Vacuity Verifier Suite (S1..S6)
# ---------------------------------------------------------------------------

def fourier_motzkin_feasible(
    ineqs: list[tuple[tuple[Fraction, ...], Fraction]],
    n_vars: int,
) -> tuple[bool, str]:
    """Exact rational Fourier-Motzkin solver for A x <= b (zero floats!).

    Detects unsatisfiable linear hypotheses (pyca/verified-garbage PR #6306 class).
    """
    cur = list(ineqs)
    for _ in range(n_vars):
        pos: list[tuple[tuple[Fraction, ...], Fraction]] = []
        neg: list[tuple[tuple[Fraction, ...], Fraction]] = []
        zero: list[tuple[tuple[Fraction, ...], Fraction]] = []
        for coeffs, rhs in cur:
            a = coeffs[0]
            rest = coeffs[1:]
            if a > 0:
                pos.append((tuple(c / a for c in rest), rhs / a))
            elif a < 0:
                # a*x + rest <= rhs  <=>  -rest/(-a) - rhs/(-a) <= x
                # keep normalized as (rest/|a|, rhs/|a|) meaning -x + rest/|a| <= rhs/|a|
                scale = -a
                neg.append((tuple(c / scale for c in rest), rhs / scale))
            else:
                zero.append((rest, rhs))
        nxt = list(zero)
        for p_c, p_r in pos:
            for n_c, n_r in neg:
                comb_c = tuple(x + y for x, y in zip(p_c, n_c, strict=True))
                comb_r = p_r + n_r
                nxt.append((comb_c, comb_r))
        # Immediate contradiction check on 0 <= rhs < 0
        for coeffs, rhs in nxt:
            if all(c == 0 for c in coeffs) and rhs < 0:
                return False, "UNSAT_VACUOUS_HYPOTHESES"
        cur = nxt
    for coeffs, rhs in cur:
        if all(c == 0 for c in coeffs) and rhs < 0:
            return False, "UNSAT_VACUOUS_HYPOTHESES"
    return True, "SAT_FEASIBLE"


def check_djinn_unambiguity(
    relation_fn: Any,
    inputs: list[tuple[int, ...]],
    outputs: list[tuple[int, ...]],
) -> tuple[bool, dict[str, Any] | None]:
    r"""Exhaustive finite-domain determinism check: forall x y1 y2, R(x,y1)/\R(x,y2) -> y1=y2."""
    for x in inputs:
        valid = [y for y in outputs if relation_fn(x, y)]
        if len(valid) > 1:
            return False, {"input": list(x), "witness_1": list(valid[0]), "witness_2": list(valid[1])}
    return True, None


def audit_lean_env_surface(
    decls: list[dict[str, Any]],
    allowed_axioms: frozenset[str],
    spec_prefix: str = "VG.Spec.",
    spec_module_prefix: str = "VerifiedGarbage.Spec",
) -> list[str]:
    """Models pyca/verified-garbage TCB/Audit.lean + wychelean AxiomCheck.lean."""
    errors: list[str] = []
    if not decls:
        errors.append("NO_AUDIT_SURFACE")
        return errors
    seen_axioms: set[str] = set()
    for d in decls:
        name = str(d["name"])
        mod = str(d["module"])
        kind = str(d.get("kind", "def"))
        attrs = set(d.get("attrs", []))
        axioms = set(d.get("axioms", []))
        seen_axioms |= axioms
        # #assert_no_compiler_overrides
        for bad_attr in ("implemented_by", "extern", "export", "csimp", "init", "builtin_init"):
            if bad_attr in attrs:
                errors.append(f"COMPILER_OVERRIDE:{bad_attr}:{name}")
        # #assert_spec_origin (non-theorems under Spec namespace must come from Spec/ module)
        if name.startswith(spec_prefix) and kind != "theorem" and not mod.startswith(spec_module_prefix):
            errors.append(f"SPEC_ORIGIN_SPOOF:{name}@{mod}")
        # #assert_standard_axioms
        for ax in sorted(axioms - allowed_axioms):
            errors.append(f"UNEXPECTED_AXIOM:{ax}:{name}")
    for unused in sorted(allowed_axioms - seen_axioms):
        errors.append(f"UNUSED_AUDITED_AXIOM:{unused}")
    return errors


def check_cuda_lifter_soundness(cuda_src: str) -> list[str]:
    """Static/structural guard catching Fortuna-laboratories/lemma Issue #14 TCB bugs 1-5."""
    findings: list[str] = []
    # Bug 1: `#pragma unroll` line opening an unclosed `/*` block comment (comment parity flip)
    for line in cuda_src.splitlines():
        if re.search(r"#\s*pragma\s+unroll\b", line):
            idx_open = line.find("/*")
            if idx_open != -1 and "*/" not in line[idx_open + 2 :]:
                findings.append("LEMMA_BUG1_PRAGMA_COMMENT_PARITY")
    # Bug 2: `unsigned` / `uint` literal or cast crossing into signed int / modulo
    if re.search(r"\b(?:unsigned\s+int|uint32_t|uint)\b", cuda_src) and re.search(
        r"\(\s*int\s*\)|0x[89a-fA-F][0-9a-fA-F]{7}|%\s*[0-9]+", cuda_src
    ):
        findings.append("LEMMA_BUG2_UINT_SIGNED_WRAPAROUND")
    # Bug 3: narrowing branch `if (t < c)` inside a reduction loop that updates accumulator `+=`
    if re.search(r"for\s*\([^)]*\)\s*\{[^}]*\+=[^}]*if\s*\(\s*[a-zA-Z_]\w*\s*<\s*\d+\s*\)", cuda_src, flags=re.S):
        findings.append("LEMMA_BUG3_REDUCTION_FRAME_CLOBBER")
    # Bug 4: side-effecting __device__ call inside branch/loop condition
    dev_fns = re.findall(r"__device__\s+\w+\s+([a-zA-Z_]\w*)\s*\([^)]*\*[^)]*\)", cuda_src)
    for fn in dev_fns:
        if re.search(rf"\b(?:if|for)\s*\([^)]*\b{re.escape(fn)}\s*\(", cuda_src):
            findings.append("LEMMA_BUG4_DOUBLE_SIDE_EFFECT_SPLIT")
        if re.search(rf"float4\s*\*[^;]*\b{re.escape(fn)}\s*\(", cuda_src):
            findings.append("LEMMA_BUG5_FLOAT4_OFFSET_4X_DUP")
    return sorted(set(findings))


DOIT_ALLOWLIST: frozenset[str] = frozenset(
    {"mov", "add", "sub", "adc", "sbb", "xor", "and", "or", "shl", "shr", "mulx", "adox", "adcx", "vpaddd", "vpxor", "ret"}
)


def audit_ct_binary_and_dit(
    mnemonics: list[str],
    call_sites: list[dict[str, str]],
) -> list[str]:
    """Combines mrosenberg/cryptoslop DOIT allowlist + pyca/verified-garbage Issue #4656 typed DIT."""
    errors: list[str] = []
    for m in mnemonics:
        op = m.strip().lower()
        if op not in DOIT_ALLOWLIST:
            errors.append(f"NON_DOIT_INSTR:{op}")
    for site in call_sites:
        fn = site["fn"]
        spec_sec = site["spec_requires"]  # "DitOn" or "DitPublic"
        token = site["token_passed"]  # "DitOn" or "DitPublic"
        if spec_sec == "DitOn" and token != "DitOn":
            errors.append(f"DIT_TYPE_MISMATCH:{fn}:needs_DitOn_got_{token}")
    return errors


def run_oracle_b() -> dict[str, Any]:
    # S1: pyca/verified-garbage PR #6306 `whole_mid`: len <= 511 and len >= 1409 (i.e. -len <= -1409)
    ok_whole_mid, code_whole_mid = fourier_motzkin_feasible(
        [((Fraction(1),), Fraction(511)), ((Fraction(-1),), Fraction(-1409))],
        n_vars=1,
    )
    require_ok((not ok_whole_mid) and code_whole_mid == "UNSAT_VACUOUS_HYPOTHESES", "S1_WHOLE_MID", "Missed whole_mid")
    # Multi-variable contradiction: x + y <= 10, x >= 7, y >= 4
    ok_mv, code_mv = fourier_motzkin_feasible(
        [
            ((Fraction(1), Fraction(1)), Fraction(10)),
            ((Fraction(-1), Fraction(0)), Fraction(-7)),
            ((Fraction(0), Fraction(-1)), Fraction(-4)),
        ],
        n_vars=2,
    )
    require_ok((not ok_mv) and code_mv == "UNSAT_VACUOUS_HYPOTHESES", "S1_MULTIVAR", "Missed 2-var contradiction")
    # Satisfiable positive control: 0 <= len <= 511
    ok_sat, code_sat = fourier_motzkin_feasible(
        [((Fraction(1),), Fraction(511)), ((Fraction(-1),), Fraction(0))],
        n_vars=1,
    )
    require_ok(ok_sat and code_sat == "SAT_FEASIBLE", "S1_POS", "False positive on satisfiable spec")

    # S2: rust-djinn unambiguity on length 0..3 over {0, 1, 2}
    domain = [t for k in range(4) for t in itertools.product((0, 1, 2), repeat=k)]

    def is_sorted(r: tuple[int, ...]) -> bool:
        return all(r[i] <= r[i + 1] for i in range(len(r) - 1))

    def sort_broken(v: tuple[int, ...], r: tuple[int, ...]) -> bool:
        return len(v) == len(r) and is_sorted(r)

    def sort_complete(v: tuple[int, ...], r: tuple[int, ...]) -> bool:
        return len(v) == len(r) and is_sorted(r) and sorted(v) == list(r)

    def lzo_len_only(v: tuple[int, ...], r: tuple[int, ...]) -> bool:
        return len(v) == len(r)

    ok_broken, wit_broken = check_djinn_unambiguity(sort_broken, domain, domain)
    require_ok((not ok_broken) and wit_broken is not None, "S2_BROKEN", "Missed sort_broken ambiguity")
    ok_lzo, wit_lzo = check_djinn_unambiguity(lzo_len_only, domain, domain)
    require_ok((not ok_lzo) and wit_lzo is not None, "S2_LZO", "Missed LZO length-only ambiguity")
    ok_complete, wit_complete = check_djinn_unambiguity(sort_complete, domain, domain)
    require_ok(ok_complete and wit_complete is None, "S2_COMPLETE", "False positive on unambiguous sort")

    # S3: Lean Environment audit (clean vs override / spec spoof / empty surface)
    std_ax = frozenset({"propext", "Quot.sound"})
    clean_decls = [
        {"name": "VG.Spec.aesApi", "module": "VerifiedGarbage.Spec.AES", "kind": "def", "attrs": [], "axioms": ["propext"]},
        {"name": "VG.Proof.aes_ok", "module": "VerifiedGarbage.Proof.AES", "kind": "theorem", "attrs": [], "axioms": ["propext", "Quot.sound"]},
    ]
    require_ok(audit_lean_env_surface(clean_decls, std_ax) == [], "S3_CLEAN", "Clean surface flagged")

    # S5: Reproduce exact numeric divergence of lemma Issue #14 Bug 3 (9-line vanilla CUDA)
    # x = 1..16 (4x4 matrix): GPU computes sum_k x[t*4 + k] = [10, 26, 42, 58],
    # while buggy lifter substitutes t -> 0 on enclosing frame => proved [10, 10, 10, 10] -> max diff = 48!
    x_mat = list(range(1, 17))
    gpu_out = [sum(x_mat[t * 4 + k] for k in range(4)) for t in range(4)]
    buggy_lifted = [sum(x_mat[0 * 4 + k] for k in range(4)) for _ in range(4)]
    bug3_max_div = max(abs(a - b) for a, b in zip(gpu_out, buggy_lifted, strict=True))
    require_ok(gpu_out == [10, 26, 42, 58] and buggy_lifted == [10, 10, 10, 10] and bug3_max_div == 48, "S5_BUG3_NUM", "Bug 3 numeric mismatch")
    # Also exact C/CUDA signed modulo vs mathematical modulo (Bug 2C): (-1) % 4 = -1 (C trunc-toward-zero) vs 3 (math/IR)
    c_mod_neg1_4 = -1 - int(Fraction(-1, 4)) * 4  # trunc toward zero => -1
    math_mod_neg1_4 = (-1) % 4  # Python/Bend Euclidean => 3
    require_ok(c_mod_neg1_4 == -1 and math_mod_neg1_4 == 3, "S5_BUG2C_MOD", "Negative modulo divergence mismatch")

    # S6: Clean CT + typed DIT positive control
    ct_clean = audit_ct_binary_and_dit(
        ["mov", "xor", "mulx", "adox", "adcx", "vpaddd", "ret"],
        [
            {"fn": "x25519_exchange", "spec_requires": "DitOn", "token_passed": "DitOn"},
            {"fn": "ed25519_verify", "spec_requires": "DitPublic", "token_passed": "DitPublic"},
        ],
    )
    require_ok(ct_clean == [], "S6_CLEAN", f"Unexpected CT errors: {ct_clean}")

    return {
        "s1_whole_mid_caught": not ok_whole_mid,
        "s1_multivar_contradiction_caught": not ok_mv,
        "s2_sort_broken_counterexample": wit_broken,
        "s2_lzo_len_only_caught": not ok_lzo,
        "s2_complete_sort_domain_inputs_verified": len(domain),
        "s3_clean_env_errors": 0,
        "s5_lemma_bug3_gpu_vs_lifted_max_divergence": bug3_max_div,
        "s5_lemma_bug2c_c_mod_vs_ir_mod": [c_mod_neg1_4, math_mod_neg1_4],
        "s6_clean_ct_dit_errors": 0,
    }


# ---------------------------------------------------------------------------
# Oracle C: Lean 4 FBIP Exclusivity & Aliasing Copy-Cliff Exact Model
# ---------------------------------------------------------------------------

def simulate_lean4_rc_copy_cliff(n_steps: int, chunk_bytes: int) -> dict[str, Any]:
    """Exact RC operational semantics for kim-em/lean-zip c/copy_within_ffi.c.

    `copySlice(src=borrowed, dest=owned)` called with `src = dest = a` inserts
    a protective `inc` so `rc(a) = 2` (non-exclusive) -> full O(len(a)) buffer
    reallocation+copy on every step! `copyWithin(a)` keeps `rc(a) = 1` -> O(chunk).
    """
    require_ok(n_steps >= 1 and chunk_bytes >= 1, "RC_ARGS", "Invalid RC sim args")
    # Aliased path (rc jumps 1 -> 2 on every call)
    cur_len = 0
    aliased_bytes_copied = 0
    for _ in range(n_steps):
        rc_inside = 2  # borrowed src + owned dest alias -> protective inc
        if rc_inside > 1:
            aliased_bytes_copied += cur_len  # forced full copy due to non-exclusivity
        aliased_bytes_copied += chunk_bytes
        cur_len += chunk_bytes

    # Exclusive in-place path (rc stays 1)
    exclusive_bytes_copied = n_steps * chunk_bytes
    # Exact closed form: chunk * n * (n + 1) / 2 vs chunk * n => ratio = (n + 1) / 2
    closed_form_aliased = chunk_bytes * n_steps * (n_steps + 1) // 2
    require_ok(aliased_bytes_copied == closed_form_aliased, "RC_CLOSED_FORM", "RC sum mismatch")
    ratio = Fraction(aliased_bytes_copied, exclusive_bytes_copied)
    require_ok(ratio == Fraction(n_steps + 1, 2), "RC_RATIO", "RC blowup ratio mismatch")
    return {
        "steps": n_steps,
        "chunk_bytes": chunk_bytes,
        "final_buffer_bytes": cur_len,
        "aliased_copySlice_bytes_copied": aliased_bytes_copied,
        "exclusive_copyWithin_bytes_copied": exclusive_bytes_copied,
        "exact_blowup_ratio_q": f"{ratio.numerator}/{ratio.denominator}",
    }


# ---------------------------------------------------------------------------
# Oracle D: Live Pure-Init Lean 4.36.0 Kernel Replay
# ---------------------------------------------------------------------------

PURE_INIT_LEAN_SRC = """\
-- Pure-Init Lean 4.36.0 Live Kernel Verification (0 Mathlib, 0 sorry, 0 bv_decide)

-- 1. Live demonstration of pyca/verified-garbage PR #6306 anti-vacuity witness:
--    `whole_mid` hypotheses (len < 512 /\\ 1409 <= len) entail False via `omega`.
theorem whole_mid_hyp_contradiction (len : Nat) (h1 : len < 512) (h2 : 1409 ≤ len) : False := by
  omega

-- 2. Live kernel proof of rust-djinn relational unambiguity for `max(a, b)`:
--    Any two outputs satisfying the relational spec must be equal.
theorem djinn_max_unambiguous (a b r1 r2 : Nat)
    (h1 : (r1 = a ∨ r1 = b) ∧ a ≤ r1 ∧ b ≤ r1)
    (h2 : (r2 = a ∨ r2 = b) ∧ a ≤ r2 ∧ b ≤ r2) : r1 = r2 := by
  omega

-- 3. Exact DetReduce-Core Q_safe signed int64 non-overflow bound:
--    N <= 2^20, M <= 2^14, Q <= 28 => N * M * 2^Q <= 2^62 < 2^63.
theorem detreduce_qsafe_nonoverflow (N M : Nat)
    (hN : N ≤ 1048576) (hM : M ≤ 16384) :
    N * M * 268435456 ≤ 4611686018427387904 := by
  have h1 : N * M ≤ 1048576 * 16384 := Nat.mul_le_mul hN hM
  have h2 : N * M * 268435456 ≤ (1048576 * 16384) * 268435456 :=
    Nat.mul_le_mul_right 268435456 h1
  exact Nat.le_trans h2 (by decide)

-- 4. Fiat-Crypto / PTX 2-limb carry-chain exactness (add.cc.u64 + addc.s64):
--    Hardware carry bit c in {0,1} and wrapped lo < 2^64 satisfy c * 2^64 + lo = aLo + bLo.
theorem two_limb_u64_carry_exact (aLo bLo : Nat)
    (ha : aLo < 18446744073709551616) (hb : bLo < 18446744073709551616) :
    (if aLo + bLo < 18446744073709551616 then 0 else 1) * 18446744073709551616 +
      (if aLo + bLo < 18446744073709551616 then aLo + bLo else aLo + bLo - 18446744073709551616) = aLo + bLo ∧
    (if aLo + bLo < 18446744073709551616 then aLo + bLo else aLo + bLo - 18446744073709551616) < 18446744073709551616 ∧
    (if aLo + bLo < 18446744073709551616 then 0 else 1) ≤ 1 := by
  by_cases h : aLo + bLo < 18446744073709551616
  · rw [ite_eq_left h, ite_eq_left h, Nat.zero_mul, Nat.zero_add]
    exact ⟨rfl, h, Nat.zero_le 1⟩
  · rw [ite_eq_right h, ite_eq_right h, Nat.one_mul]
    have hge : 18446744073709551616 ≤ aLo + bLo := Nat.le_of_not_lt h
    refine ⟨Nat.add_sub_of_le hge, ?_, Nat.le_refl 1⟩
    exact Nat.sub_lt_left_of_lt_add hge (Nat.add_lt_add ha hb)

#print axioms whole_mid_hyp_contradiction
#print axioms djinn_max_unambiguous
#print axioms detreduce_qsafe_nonoverflow
#print axioms two_limb_u64_carry_exact
"""


def run_oracle_d_live_lean() -> dict[str, Any]:
    lean_bin = shutil.which("lean")
    require_ok(lean_bin is not None, "LEAN_MISSING", "lean binary not found on PATH")
    ver_proc = subprocess.run(
        [str(lean_bin), "--version"],
        capture_output=True,
        text=True,
        timeout=20,
        check=False,
    )
    require_ok(ver_proc.returncode == 0, "LEAN_VERSION_ERR", ver_proc.stderr.strip())
    ver_line = ver_proc.stdout.strip().splitlines()[0] if ver_proc.stdout.strip() else ""
    require_ok("4.36.0" in ver_line, "LEAN_VERSION_MISMATCH", f"Unexpected Lean version: {ver_line}")

    with tempfile.TemporaryDirectory(prefix="p435_lean_") as tmpdir:
        lean_file = Path(tmpdir) / "P435KernelWitness.lean"
        lean_file.write_text(PURE_INIT_LEAN_SRC, encoding="utf-8")
        proc = subprocess.run(
            [str(lean_bin), str(lean_file)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        require_ok(
            proc.returncode == 0,
            "LEAN_KERNEL_FAIL",
            f"RC={proc.returncode} stdout={proc.stdout!r} stderr={proc.stderr!r}",
        )
        require_ok(proc.stderr.strip() == "", "LEAN_STDERR_NONEMPTY", proc.stderr.strip())

    lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
    expected_thms = [
        "whole_mid_hyp_contradiction",
        "djinn_max_unambiguous",
        "detreduce_qsafe_nonoverflow",
        "two_limb_u64_carry_exact",
    ]
    axiom_map: dict[str, list[str]] = {}
    forbidden_axioms = {"sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"}
    for ln in lines:
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        if m_none:
            axiom_map[m_none.group(1)] = []
        elif m_some:
            axs = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
            axiom_map[m_some.group(1)] = axs
    require_ok(set(axiom_map.keys()) == set(expected_thms), "LEAN_THM_SET", f"Got {sorted(axiom_map.keys())}")
    for thm, axs in axiom_map.items():
        for ax in axs:
            require_ok(
                ax not in forbidden_axioms and "_native.bv_decide" not in ax,
                "LEAN_FORBIDDEN_AXIOM",
                f"{thm} used forbidden axiom {ax}",
            )
    return {
        "lean_version": ver_line,
        "pure_init_theorems_checked": len(expected_thms),
        "axioms_by_theorem": {k: axiom_map[k] for k in expected_thms},
        "zero_sorry_zero_choice_zero_bvdecide": True,
    }


# ---------------------------------------------------------------------------
# Oracle E: License Quarantine, lemma P419->P435 Delta & R5 Negative Controls
# ---------------------------------------------------------------------------

def run_oracle_e(raw_dir: Path) -> dict[str, Any]:
    lic_path = raw_dir / "repo_licenses.json"
    lemma_path = raw_dir / "p8_lemma_repo.json"
    prs_path = raw_dir / "p8_lemma_prs.json"
    branches_path = raw_dir / "p8_lemma_branches.json"
    interpose_path = raw_dir / "interpose_p435.json"

    for p in (lic_path, lemma_path, prs_path, branches_path, interpose_path):
        require_ok(p.is_file() and not p.is_symlink(), "RAW_FILE_MISSING", f"Missing raw artifact: {p.name}")

    repos = strict_json_loads(lic_path.read_text(encoding="utf-8"))
    require_ok(isinstance(repos, list) and len(repos) == 12, "REPO_LIST_LEN", f"Expected 12 repos, got {len(repos)}")
    quarantined: list[str] = []
    permissive_or_dual: list[str] = []
    for r in repos:
        require_ok(r.get("private") is False, "NON_PUBLIC_REPO", f"Repo not public: {r.get('full_name')}")
        lic = r.get("license")
        spdx = lic.get("spdx_id") if isinstance(lic, dict) else None
        if spdx is None:
            quarantined.append(str(r["full_name"]))
        else:
            permissive_or_dual.append(str(r["full_name"]))
    require_ok(quarantined == ["formosa-crypto/libjade"], "QUARANTINE_EXACT", f"Unexpected quarantine: {quarantined}")
    require_ok(len(permissive_or_dual) == 11, "PERMISSIVE_COUNT", "Expected 11 permissive/dual repos")
    # Confirm zero local files from quarantined libjade in raw_dir
    libjade_files = [p.name for p in raw_dir.iterdir() if "libjade" in p.name.lower()]
    require_ok(len(libjade_files) == 0, "QUARANTINE_LEAK", f"Found quarantined files: {libjade_files}")

    # Verify lemma delta vs P419 baseline (5 stars, 26 branches, 11 PRs, 0 open issues)
    lemma_repo = strict_json_loads(lemma_path.read_text(encoding="utf-8"))
    lemma_prs = strict_json_loads(prs_path.read_text(encoding="utf-8"))
    lemma_branches = strict_json_loads(branches_path.read_text(encoding="utf-8"))
    require_ok(lemma_repo["stargazers_count"] > 5, "LEMMA_STAR_DELTA", "Expected star growth")
    require_ok(len(lemma_branches) > 26, "LEMMA_BRANCH_DELTA", "Expected branch growth")
    require_ok(len(lemma_prs) > 11, "LEMMA_PR_DELTA", "Expected PR growth")
    require_ok(lemma_repo["open_issues_count"] >= 2, "LEMMA_ISSUE_DELTA", "Expected open issue/PR delta")

    interpose = strict_json_loads(interpose_path.read_text(encoding="utf-8"))
    require_ok(
        interpose.get("schema") == "aletheia.turn0_interpose.v1" and interpose.get("pillars_total") == 7,
        "SOP19_SCHEMA",
        "Invalid SOP-19 interposition receipt",
    )

    return {
        "public_repos_audited": len(repos),
        "permissive_or_dual_licensed": len(permissive_or_dual),
        "null_license_quarantined": quarantined,
        "quarantined_local_files": 0,
        "lemma_delta": {
            "stars_p419_to_p435": [5, lemma_repo["stargazers_count"]],
            "branches_p419_to_p435": [26, len(lemma_branches)],
            "prs_p419_to_p435": [11, len(lemma_prs)],
            "open_issues_and_prs": lemma_repo["open_issues_count"],
        },
        "sop19_pillars_hit": f"{interpose['pillars_hit']}/{interpose['pillars_total']}",
    }


def run_r5_negative_controls() -> dict[str, Any]:
    """10 domain-valid R5 negative controls hitting real verifiers (zero self-throws)."""
    caught: dict[str, str] = {}

    # R5-1: Fiat-Crypto limb overflow (>= 2^64) rejected by fe_eval_u64x4
    try:
        fe_eval_u64x4((1 << 64, 0, 0, 0))
    except VerifyError as exc:
        caught["r5_1_fiat_limb_overflow"] = exc.code
    require_ok(caught.get("r5_1_fiat_limb_overflow") == "LIMB_OVERFLOW", "R5_1_MISS", "Missed limb overflow")

    # R5-2: Curve25519 unsaturated limb precondition (>= 2^52) rejected
    try:
        fe_mul_25519_5x51_carry((1 << 52, 0, 0, 0, 0), (1, 0, 0, 0, 0))
    except VerifyError as exc:
        caught["r5_2_c25519_limb_precond"] = exc.code
    require_ok(caught.get("r5_2_c25519_limb_precond") == "LIMB_PRECOND_25519", "R5_2_MISS", "Missed 25519 bound")

    # R5-3: DetReduce int64 signed overflow rejected
    try:
        int64_checked_add(INT64_MAX, 1)
    except VerifyError as exc:
        caught["r5_3_int64_overflow"] = exc.code
    require_ok(caught.get("r5_3_int64_overflow") == "INT64_SIGNED_OVERFLOW", "R5_3_MISS", "Missed int64 overflow")

    # R5-4: 2-limb 127-bit signed overflow rejected
    try:
        two_limb_add((INT64_MAX, MASK_64), (0, 1))
    except VerifyError as exc:
        caught["r5_4_twolimb_overflow"] = exc.code
    require_ok(caught.get("r5_4_twolimb_overflow") == "TWOLIMB_SIGNED_OVERFLOW", "R5_4_MISS", "Missed 2-limb overflow")

    # R5-5: S3 Lean compiler override (@[implemented_by], @[csimp]) + Spec origin spoof rejected
    bad_decls = [
        {"name": "VG.Spec.fakeAes", "module": "VerifiedGarbage.Proof.Cheat", "kind": "def", "attrs": ["implemented_by"], "axioms": ["propext"]},
        {"name": "VG.Proof.cheat", "module": "VerifiedGarbage.Proof.Cheat", "kind": "theorem", "attrs": ["csimp"], "axioms": ["propext", "Lean.ofReduceBool"]},
    ]
    errs_s3 = audit_lean_env_surface(bad_decls, frozenset({"propext", "Quot.sound"}))
    require_ok(
        any(e.startswith("COMPILER_OVERRIDE:implemented_by") for e in errs_s3)
        and any(e.startswith("COMPILER_OVERRIDE:csimp") for e in errs_s3)
        and any(e.startswith("SPEC_ORIGIN_SPOOF") for e in errs_s3)
        and any(e.startswith("UNEXPECTED_AXIOM:Lean.ofReduceBool") for e in errs_s3)
        and any(e.startswith("UNUSED_AUDITED_AXIOM:Quot.sound") for e in errs_s3),
        "R5_5_MISS",
        f"Incomplete S3 catches: {errs_s3}",
    )
    caught["r5_5_lean_env_audit_catches"] = str(len(errs_s3))

    # R5-6: S3 empty audit surface (wychelean NO_AUDIT_SURFACE) rejected
    errs_empty = audit_lean_env_surface([], frozenset({"propext"}))
    require_ok(errs_empty == ["NO_AUDIT_SURFACE"], "R5_6_MISS", f"Missed empty surface: {errs_empty}")
    caught["r5_6_empty_audit_surface"] = errs_empty[0]

    # R5-7: S5 lemma Issue #14 CUDA-lifter bugs 1, 2, 3, 4, 5 all caught
    adv_cuda = (
        "__device__ int bump(float* acc, float v) { acc[0] += v; return 1; }\n"
        "__global__ void f(float* o, const float* x) {\n"
        "  unsigned int u = 0x80000001u; int q = (int)u % 4;\n"
        "  #pragma unroll /*\n"
        "  // */ /*\n"
        "  for (int k = 0; k < 4; k++) { s += x[t * 4 + k]; if (t < 1) { float d = 0.0f; } }\n"
        "  if (b < bump(acc, x[0])) { float4 v = *(const float4*)(x + bump(acc, x[0])); }\n"
        "}\n"
    )
    cuda_errs = check_cuda_lifter_soundness(adv_cuda)
    expected_cuda_codes = [
        "LEMMA_BUG1_PRAGMA_COMMENT_PARITY",
        "LEMMA_BUG2_UINT_SIGNED_WRAPAROUND",
        "LEMMA_BUG3_REDUCTION_FRAME_CLOBBER",
        "LEMMA_BUG4_DOUBLE_SIDE_EFFECT_SPLIT",
        "LEMMA_BUG5_FLOAT4_OFFSET_4X_DUP",
    ]
    require_ok(cuda_errs == expected_cuda_codes, "R5_7_MISS", f"Got {cuda_errs}")
    caught["r5_7_lemma_cuda_lifter_bugs_caught"] = str(len(cuda_errs))

    # R5-8: S6 Non-DOIT instruction (idiv) + typed DIT mismatch (Why::PublicKey on x25519_exchange)
    ct_errs = audit_ct_binary_and_dit(
        ["mov", "idiv", "ret"],
        [{"fn": "x25519_exchange", "spec_requires": "DitOn", "token_passed": "DitPublic"}],
    )
    require_ok(
        "NON_DOIT_INSTR:idiv" in ct_errs and "DIT_TYPE_MISMATCH:x25519_exchange:needs_DitOn_got_DitPublic" in ct_errs,
        "R5_8_MISS",
        f"Got {ct_errs}",
    )
    caught["r5_8_ct_and_dit_catches"] = str(len(ct_errs))

    # R5-9: Strict JSON duplicate-key rejection
    try:
        strict_json_loads('{"a": 1, "a": 2}')
    except VerifyError as exc:
        caught["r5_9_json_dup_key"] = exc.code
    require_ok(caught.get("r5_9_json_dup_key") == "JSON_DUP_KEY", "R5_9_MISS", "Missed dup JSON key")

    # R5-10: Strict JSON non-finite float / bool-vs-int type distinction
    try:
        strict_json_loads('{"x": 1e999}')
    except VerifyError as exc:
        caught["r5_10_json_nonfinite"] = exc.code
    require_ok(caught.get("r5_10_json_nonfinite") == "JSON_NONFINITE_FLOAT", "R5_10_MISS", "Missed 1e999")
    require_ok(not strict_json_eq(True, 1) and not strict_json_eq(False, 0), "R5_10_BOOL_INT", "bool==int leak")

    return {"r5_controls_passed": len(caught), "controls": caught}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Independent $0 CPU verification for P435.")
    parser.add_argument(
        "--raw-dir",
        default=None,
        help="Path to fv_codegen_raw directory (default: sibling fv_codegen_raw/).",
    )
    parser.add_argument("--test", action="store_true", help="Run full oracle + R5 negative-control suite.")
    args = parser.parse_args(argv)

    script_dir = Path(__file__).resolve().parent
    raw_dir = Path(args.raw_dir).resolve() if args.raw_dir else (script_dir / "fv_codegen_raw")

    result: dict[str, Any] = {
        "schema": "aletheia.p435_fv_codegen_verify.v1",
        "cpu_only": os.environ.get("CUDA_VISIBLE_DEVICES", "") == "",
        "weights_used": 0,
        "oracle_a_fiat_detreduce": run_oracle_a(),
        "oracle_b_antislop_suite": run_oracle_b(),
        "oracle_c_lean4_rc_cliff": simulate_lean4_rc_copy_cliff(512, 16),
        "oracle_d_live_lean436": run_oracle_d_live_lean(),
        "oracle_e_license_and_delta": run_oracle_e(raw_dir),
        "r5_negative_controls": run_r5_negative_controls(),
    }
    digest = payload_sha256(result)
    envelope = {"status": "PASS", "payload_sha256": digest, "result": result}
    sys.stdout.write(json.dumps(envelope, sort_keys=True, indent=2, ensure_ascii=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
