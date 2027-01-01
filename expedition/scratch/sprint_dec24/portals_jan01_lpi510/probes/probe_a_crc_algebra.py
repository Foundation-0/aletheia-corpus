#!/usr/bin/env python3
"""Probe A: exact GF(2)[x] algebra of the CRC-32 forge claims (paper Section 4.5).

Zero bare asserts: every check prints an explicit int/bool witness.
Repo under test: raw_t0/turing-zip (turingzip/crc.py used for cross-check).
"""
import random
import sys
from zlib import crc32

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi510/raw_t0/turing-zip"
sys.path.insert(0, REPO)
from turingzip.crc import crc_effect, own_crc, solve  # noqa: E402

random.seed(479)

print("== A1. CRC-32 is affine over GF(2) for equal-length messages ==")
print("   claim: crc(m1)^crc(m2)^crc(m1^m2)^crc(0^len) == 0")
bad = 0
for _ in range(300):
    n = random.randint(1, 96)
    m1 = bytes(random.randrange(256) for _ in range(n))
    m2 = bytes(random.randrange(256) for _ in range(n))
    x = bytes(a ^ b for a, b in zip(m1, m2))
    if crc32(m1) ^ crc32(m2) ^ crc32(x) ^ crc32(bytes(n)) != 0:
        bad += 1
print(f"   trials=300 failures={bad}  -> {'CONFIRMED' if bad == 0 else 'FALSIFIED'}")

print("== A2. CRC-32 polynomial P = 0x104C11DB7 is primitive over GF(2) ==")
P_LOW = 0x04C11DB7
MOD = (1 << 32) | P_LOW  # full degree-32 modulus, monic


def mulmod(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & (1 << 32):
            a ^= MOD
    return r & 0xFFFFFFFF


def powmod(x, e):
    r = 1
    while e:
        if e & 1:
            r = mulmod(r, x)
        x = mulmod(x, x)
        e >>= 1
    return r


X = 2  # the element x in GF(2)[x]/(P)
N = 2**32 - 1
print(f"   X^(2^32-1) mod P == 1 : {powmod(X, N) == 1}")
allprime = True
for q in (3, 5, 17, 257, 65537):  # prime factors of 2^32-1
    r = powmod(X, N // q)
    ok = r != 1
    allprime &= ok
    print(f"   X^((2^32-1)/{q}) mod P = {r:#010x} != 1 : {ok}")
print(f"   => ord(X) = 2^32-1 exactly: {powmod(X, N) == 1 and allprime}")
print("   => GF(2)[x]/(P) is a field and X generates its multiplicative group:",
      powmod(X, N) == 1 and allprime)

print("== A3. paper's invertibility argument: effect = X^i (once) or X^i(1+X^k) (twice) ==")
# two occurrences of the same 32-bit word at bit-distance k: factor (1 + X^k).
# 1 + X^k == 0 in the field iff X^k == 1 iff k ≡ 0 mod (2^32-1) (since ord(X)=2^32-1).
k_small = 8 * 57885  # bit distance well below 2^32-1
print(f"   X^{k_small} == 1 ? {powmod(X, k_small) == 1}  (must be False for k < 2^32-1)")
print(f"   1 + X^{k_small} != 0 : {powmod(X, k_small) != 1}")

print("== A4. rank of the 4-free-byte forge map (repo's own crc_effect) ==")


def rank32(columns):
    basis = {}
    for c in columns:
        v = c
        while v:
            top = v.bit_length()
            if top in basis:
                v ^= basis[top]
            else:
                basis[top] = v
                break
    return len(basis)


cases = [
    ("single occurrence, mid-message", 1000, [500]),
    ("single occurrence, at end", 1000, [996]),
    ("two occurrences (state code: select+header copies)", 57885, [15, 57881]),
    ("two occurrences close together", 1000, [100, 104]),
    ("three occurrences", 2000, [10, 1000, 1996]),
]
for label, size, places in cases:
    cols = crc_effect(size, places)
    r = rank32(cols)
    # also try to solve for a random target with the repo's solver
    try:
        tgt = random.randrange(1, 2**32)
        sol = solve(cols, tgt)
        # verify constructively
        msg = bytearray(size)
        for p in places:
            for i in range(32):
                if sol >> i & 1:
                    msg[p + i // 8] ^= 1 << (i % 8)
        got = crc32(bytes(msg)) ^ crc32(bytes(size))
        verified = got == tgt
    except ValueError as e:
        verified = f"solve raised: {e}"
    print(f"   {label:55s} size={size:6d} places={places!s:20s} rank={r}/32 solve-verified={verified}")

print("== A5. self-referential fixed point c = CRC(output containing c) (repo's own_crc) ==")


def build(c):
    m = bytearray(100)
    m[40:44] = c.to_bytes(4, "little")
    m[80:84] = c.to_bytes(4, "little")  # two copies, as in the real instructions
    return bytes(m)


c = own_crc(build)
print(f"   solved c = {c:#010x}; crc32(build(c)) = {crc32(build(c)):#010x}; equal: {crc32(build(c)) == c}")
# uniqueness: the equation is (1+g)c = b over GF(2^32); check 1+g != 0 by
# testing that a second solution does not exist: perturb and re-solve target
cols = [crc32(build(1 << i)) ^ crc32(build(0)) ^ (1 << i) for i in range(32)]
print(f"   rank of fixed-point system = {rank32(cols)}/32 (32 => unique solution)")

print("== A6. Adler-32 presence in repo (mission asked to catalog it) ==")
import subprocess
out = subprocess.run(["grep", "-rn", "adler", REPO + "/turingzip", REPO + "/lean", "--include=*.py", "--include=*.lean"],
                     capture_output=True, text=True)
print("   grep adler in turingzip/ + lean/:", repr(out.stdout.strip()[:400]) or "NO MATCHES")
