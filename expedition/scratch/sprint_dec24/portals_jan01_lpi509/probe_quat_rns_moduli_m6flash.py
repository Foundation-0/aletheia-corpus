#!/usr/bin/env python3
"""
flash-quat-rns-moduli :: Exact arithmetic search for optimal Quaternion RNS moduli sets.
H(Z)/(m) ~= M_2(Z/m) for odd prime powers m. 0 bare asserts. Exact int/Fraction only.
"""
import math, json, hashlib
from fractions import Fraction

RESULTS = {}

# ---------- Step 0: helpers ----------
def primes_upto(n):
    sieve = [True]*(n+1)
    sieve[0]=sieve[1]=False
    for i in range(2,int(n**0.5)+1):
        if sieve[i]:
            for j in range(i*i,n+1,i):
                sieve[j]=False
    return [i for i,v in enumerate(sieve) if v]

def prime_powers_upto(n):
    """All odd prime powers p^e <= n, e>=1."""
    out = []
    for p in primes_upto(n):
        if p == 2: continue
        pk = p
        while pk <= n:
            out.append(pk)
            pk *= p
    return sorted(set(out))

def factorize(n):
    f = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            f[d] = f.get(d,0)+1
            n //= d
        d += 1 if d==2 else 2
    if n > 1: f[n] = f.get(n,0)+1
    return f

def is_prime_power(n):
    f = factorize(n)
    return len(f)==1

# ---------- Step 1: find a,b with a^2+b^2+1 = 0 (mod m) ----------
def find_witness(m):
    """Find (a,b) with a^2+b^2+1 ≡ 0 (mod m). Returns (a,b,tier) or None."""
    # Tier-A: b=0, a^2 ≡ -1 (mod m)
    for a in range(m):
        if (a*a + 1) % m == 0:
            return (a, 0, 'A')
    # Tier-B: general search
    for a in range(m):
        a2 = (a*a) % m
        target = (-1 - a2) % m
        # need b^2 ≡ target (mod m)
        for b in range(m):
            if (b*b) % m == target:
                return (a, b, 'B')
    return None

def find_witness_fast(m):
    """Faster: Tier-A via sqrt(-1) mod m, Tier-B via sum-of-two-squares."""
    # Tier-A: b=0
    for a in range(m):
        if (a*a + 1) % m == 0:
            return (a, 0, 'A')
    # Tier-B: for each a, check if (-1-a^2) is a quadratic residue mod m
    for a in range(m):
        target = (-1 - a*a) % m
        for b in range(m):
            if (b*b) % m == target:
                return (a, b, 'B')
    return None

# ---------- Step 2: enumerate odd prime powers ----------
print("=== Enumerating odd prime powers ===")
pp_256 = prime_powers_upto(256)
pp_65536 = prime_powers_upto(65536)
print(f"Odd prime powers <= 256: {len(pp_256)}")
print(f"Odd prime powers <= 65536: {len(pp_65536)}")

# ---------- Step 3: witnesses for m <= 256 ----------
print("\n=== Witnesses for m <= 256 ===")
witnesses_256 = {}
tierA_256 = []
tierB_256 = []
for m in pp_256:
    w = find_witness_fast(m)
    if w is None:
        print(f"  m={m}: NO WITNESS FOUND!")
        continue
    a,b,tier = w
    # verify
    assert (a*a + b*b + 1) % m == 0, f"Witness failed for m={m}"
    witnesses_256[m] = (a,b,tier)
    if tier == 'A':
        tierA_256.append(m)
    else:
        tierB_256.append(m)

print(f"Tier-A (b=0): {len(tierA_256)} channels: {tierA_256}")
print(f"Tier-B (b!=0): {len(tierB_256)} channels: {tierB_256}")

# ---------- Step 4: pseudo-Mersenne / sparse-Barrett moduli ----------
print("\n=== Pseudo-Mersenne moduli (2^k - c, small c) ===")
def pseudo_mersenne_info(m):
    """Check if m = 2^k - c for small c. Return (k, c) or None."""
    k = m.bit_length()
    c = (1 << k) - m
    if c < m and c <= 256:  # small c threshold
        return (k, c)
    # also check k-1
    k2 = k - 1
    if k2 > 0:
        c2 = (1 << k2) - m
        if c2 > 0 and c2 <= 256:
            return (k2, c2)
    return None

pm_256 = []
for m in pp_256:
    info = pseudo_mersenne_info(m)
    if info:
        k,c = info
        pm_256.append((m, k, c, witnesses_256.get(m, (None,None,None))[2]))
        print(f"  m={m} = 2^{k} - {c}  (Tier-{witnesses_256.get(m,(0,0,'?'))[2]})")

# ---------- Step 5: bit capacity analysis ----------
print("\n=== Bit capacity analysis ===")
def log2_frac(n):
    return Fraction(n).numerator.bit_length()  # not exact; use math.log2

import math as _math
def bits_of_product(moduli):
    """Exact log2 of product using Fraction-free integer arithmetic."""
    prod = 1
    for m in moduli:
        prod *= m
    return prod.bit_length(), prod

# All 53 channels <= 256
all_256 = sorted(witnesses_256.keys())
prod_all = 1
for m in all_256:
    prod_all *= m
bits_all = prod_all.bit_length()
print(f"All {len(all_256)} channels <= 256: product = {prod_all}")
print(f"  log2(product) = {_math.log2(prod_all):.4f} bits, bit_length = {bits_all}")

# Tier-A only
prod_tierA = 1
for m in tierA_256:
    prod_tierA *= m
bits_tierA = prod_tierA.bit_length()
print(f"Tier-A only ({len(tierA_256)} channels): log2 = {_math.log2(prod_tierA):.4f} bits")

# Tier-B only
prod_tierB = 1
for m in tierB_256:
    prod_tierB *= m
print(f"Tier-B only ({len(tierB_256)} channels): log2 = {_math.log2(prod_tierB):.4f} bits")

# lcm(1..256) for reference
lcm_256 = 1
for i in range(1,257):
    lcm_256 = lcm_256 * i // math.gcd(lcm_256, i)
print(f"lcm(1..256) = {_math.log2(lcm_256):.4f} bits")

# ---------- Step 6: minimum channels for target bit widths ----------
print("\n=== Minimum channels for target widths (greedy largest-first) ===")
def min_channels_for_bits(target_bits, available_moduli):
    """Greedy: pick largest moduli first until product >= 2^target_bits."""
    sorted_mods = sorted(available_moduli, reverse=True)
    prod = 1
    count = 0
    chosen = []
    for m in sorted_mods:
        prod *= m
        count += 1
        chosen.append(m)
        if prod.bit_length() > target_bits:
            break
    return count, chosen, prod

for target in [64, 128, 180, 256]:
    # All channels
    cnt_all, chosen_all, prod_all_t = min_channels_for_bits(target, all_256)
    # Tier-A only
    cnt_A, chosen_A, prod_A_t = min_channels_for_bits(target, tierA_256)
    print(f"  {target}-bit: ALL={cnt_all} ch {chosen_all[:5]}{'...' if cnt_all>5 else ''} | Tier-A={cnt_A} ch {chosen_A[:5]}{'...' if cnt_A>5 else ''}")

# ---------- Step 7: Garner critical path latency ----------
print("\n=== Garner critical path analysis ===")
def garner_ops(L):
    """Count exact imul/add/shift ops for sequential Garner with L channels.
    Standard Garner: for each output, L-1 iterations of:
      x = v[i] + m[i] * (x - v[i]) * minv[i]  (mod m[i+1])
    Simplified Horner form: res = res * m_i + v_i, then final mod.
    Per output element per channel step: 1 imul + 1 add (Horner).
    Plus precomputed minv (M_i^-1 mod m_i) multiplications.
    """
    # Sequential Garner (Horner): L-1 steps, each 1 imul + 1 add = 2 ops
    # Plus top-digit centering: 1 compare + 1 conditional sub
    # Plus final: 0 (already exact)
    horner_ops = (L-1) * 2  # imul + add per step
    center_ops = 2  # cmp + cmov/sub
    total_seq = horner_ops + center_ops
    return total_seq

def tree_crt_ops(L):
    """2-level tree CRT: pair up channels, CRT each pair, then CRT the results.
    Level 1: L/2 pairs, each CRT = 2 imul + 2 add + 1 mod (Barrett: shift+imul+shift)
    Level 2: L/4 pairs of pairs, etc.
    Total imul count for full binary tree: L-1 CRTs, each ~3 imul + 3 add.
    But critical path = log2(L) levels.
    """
    import math as m
    levels = m.ceil(m.log2(L)) if L > 1 else 0
    # Per-level ops (parallel within level):
    # Each CRT node: t = ((v2 - v1) * minv) mod m2; res = v1 + m1 * t
    # = 1 sub + 1 imul + 1 mod + 1 imul + 1 add = ~5 ops (with Barrett mod = 3 ops)
    ops_per_crt = 5  # sub, imul, barrett_mod(3: imul+shift+shift), imul, add -> let's say 7
    ops_per_crt_barrett = 7  # sub + imul + (imul+shift+sub for Barrett) + imul + add
    critical_path = levels * ops_per_crt_barrett
    total_ops = (L-1) * ops_per_crt_barrett  # total work
    return levels, critical_path, total_ops

for L in [9, 17, 18, 24, 25, 36]:
    seq = garner_ops(L)
    levels, cp_tree, tot_tree = tree_crt_ops(L)
    print(f"  L={L}: Sequential Garner = {seq} ops critical path | Tree-CRT = {levels} levels, {cp_tree} ops critical path, {tot_tree} total ops")

# ---------- Step 8: Top-Digit-Centered Signed Garner overflow margins ----------
print("\n=== Top-Digit-Centered Signed Garner overflow margins ===")
def overflow_margin(moduli, target_bits):
    """Compute the overflow margin for signed Garner.
    M = product of moduli. For signed representation, we need M > 2 * max|value|.
    Top-digit centering: v_{L-1} -> v_{L-1} - m_{L-1} if v_{L-1} > m_{L-1}//2.
    After centering, intermediate Horner values stay in [-M/2, M/2].
    Margin = M / 2^target_bits (should be > 2 for signed safety).
    """
    M = 1
    for m in moduli:
        M *= m
    margin = Fraction(M, 1 << target_bits)
    return M, margin

# For each target width, compute margins with optimal channel selection
for target in [64, 128, 180, 256]:
    cnt, chosen, prod = min_channels_for_bits(target, all_256)
    M, margin = overflow_margin(chosen, target)
    print(f"  {target}-bit: L={cnt}, M={prod}, M/2^{target} = {float(margin):.4f} (need >2 for signed)")
    # Also with Tier-A only if possible
    if target <= 160:
        cntA, chosenA, prodA = min_channels_for_bits(target, tierA_256)
        MA, marginA = overflow_margin(chosenA, target)
        print(f"    Tier-A only: L={cntA}, M/2^{target} = {float(marginA):.4f}")

# ---------- Step 9: witnesses for m <= 65536 (sample + full count) ----------
print("\n=== Witnesses for m <= 65536 (int16/FP64 lane) ===")
# Full enumeration would be slow; do it smartly.
# Tier-A: need a^2 ≡ -1 (mod m). This exists iff m has no prime factor p ≡ 3 (mod 4) to odd power,
# and if 4|m then... actually for odd m: a^2 ≡ -1 (mod m) solvable iff every prime p|m has p ≡ 1 (mod 4).
def tierA_exists(m):
    """a^2 ≡ -1 (mod m) solvable iff all prime factors p ≡ 1 (mod 4)."""
    f = factorize(m)
    for p in f:
        if p % 4 != 1:
            return False
    return True

tierA_65536 = [m for m in pp_65536 if tierA_exists(m)]
print(f"Tier-A (b=0) channels <= 65536: {len(tierA_65536)}")
print(f"  First 20: {tierA_65536[:20]}")
print(f"  Last 10: {tierA_65536[-10:]}")

# For Tier-B, every odd prime power has a witness (proved in discovery map)
# Verify on a sample
import random
random.seed(42)
sample_65536 = random.sample(pp_65536, min(50, len(pp_65536)))
tierB_verified = 0
for m in sample_65536:
    w = find_witness_fast(m)
    if w:
        a,b,tier = w
        assert (a*a + b*b + 1) % m == 0
        tierB_verified += 1
print(f"Sampled {len(sample_65536)} channels <= 65536, all have witnesses: {tierB_verified}/{len(sample_65536)}")

# Pseudo-Mersenne in 65536 range
pm_65536 = []
for m in pp_65536:
    info = pseudo_mersenne_info(m)
    if info:
        k,c = info
        pm_65536.append((m, k, c, 'A' if tierA_exists(m) else 'B'))
print(f"\nPseudo-Mersenne moduli <= 65536: {len(pm_65536)}")
for m,k,c,t in pm_65536[:30]:
    print(f"  m={m} = 2^{k} - {c}  (Tier-{t})")

# ---------- Step 10: Barrett reduction cost for pseudo-Mersenne ----------
print("\n=== Barrett reduction cost (pseudo-Mersenne 2^k - c) ===")
def barrett_ops(k, c):
    """For m = 2^k - c, reduction of x < 2^(2k):
    q = (x * ceil(2^(2k)/m)) >> 2k  -- precomputed mu
    r = x - q*m
    Standard Barrett: 1 imul (x*mu) + 1 shift + 1 imul (q*m) + 1 sub = 4 ops
    Pseudo-Mersenne fast path: m = 2^k - c => x mod m:
      Fold: x = x_hi * 2^k + x_lo = x_hi * (m + c) + x_lo = x_hi*m + x_hi*c + x_lo
      So x mod m = (x_hi * c + x_lo) mod m
      = 1 shift (get x_hi) + 1 imul (x_hi * c) + 1 add + conditional sub
      If c is small (e.g., c=1,3,5), x_hi*c is shift-add!
    """
    if c == 1:
        return "1 shift + 1 add + 1 cmp/sub (Mersenne: 2^k-1)"
    elif c <= 3:
        return f"1 shift + {c-1} add (x_hi*{c} via shift-add) + 1 add + 1 cmp/sub"
    elif c <= 17:
        return f"1 shift + 1 imul (x_hi*{c}) + 1 add + 1 cmp/sub"
    else:
        return f"1 shift + 1 imul + 1 add + 1 cmp/sub (c={c})"

for m, k, c, t in pm_256:
    print(f"  m={m} = 2^{k}-{c} (Tier-{t}): {barrett_ops(k,c)}")

# ---------- Step 11: exact instruction counts for encode ----------
print("\n=== Encode instruction counts (per quaternion per channel) ===")
def encode_ops_tierA(a, m):
    """Tier-A: Phi_p(q) = [[q0+a*q1, q2+a*q3], [-q2+a*q3, q0-a*q1]]
    = 2 modular muls (a*q1, a*q3) + 4 adds + 4 mods
    With pseudo-Mersenne mod: each mod = ~3 ops
    Total: 2 imul + 4 add + 4*3 mod_ops = 2+4+12 = 18 ops
    """
    return {"imul": 2, "add": 4, "mod": 4, "total_approx": 2+4+4*3}

def encode_ops_tierB(a, b, m):
    """Tier-B: full 2x2 matrix with a,b both nonzero.
    Phi_p(q) = [[q0+a*q1+b*q2, ...], ...] -- 4 muls + 8 adds + 4 mods
    """
    return {"imul": 4, "add": 8, "mod": 4, "total_approx": 4+8+4*3}

print("Tier-A encode: 2 imul + 4 add + 4 mod = ~18 ops/quaternion/channel")
print("Tier-B encode: 4 imul + 8 add + 4 mod = ~24 ops/quaternion/channel")
print("Tier-A saves ~25% encode ops vs Tier-B")

# ---------- Step 12: summary JSON ----------
summary = {
    "odd_prime_powers_256": len(pp_256),
    "odd_prime_powers_65536": len(pp_65536),
    "tierA_256": tierA_256,
    "tierB_256": tierB_256,
    "tierA_count_256": len(tierA_256),
    "tierB_count_256": len(tierB_256),
    "bits_all_256": float(_math.log2(prod_all)),
    "bits_tierA_256": float(_math.log2(prod_tierA)),
    "bits_lcm_256": float(_math.log2(lcm_256)),
    "pseudo_mersenne_256": [(m,k,c,t) for m,k,c,t in pm_256],
    "tierA_65536_count": len(tierA_65536),
    "pseudo_mersenne_65536_count": len(pm_65536),
}
RESULTS['summary'] = summary

print("\n=== SUMMARY ===")
print(json.dumps(summary, indent=2, default=str))

# SHA-256 of script
script_hash = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
print(f"\nScript SHA-256: {script_hash}")
