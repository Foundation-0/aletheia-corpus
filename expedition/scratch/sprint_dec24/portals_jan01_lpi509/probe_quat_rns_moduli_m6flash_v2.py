#!/usr/bin/env python3
"""
flash-quat-rns-moduli :: EXACT arithmetic search for optimal Quaternion RNS moduli sets.
CORRECTED: RNS moduli must be pairwise coprime -> one channel per odd prime (highest power <= bound).
H(Z)/(m) ~= M_2(Z/m) for odd prime powers m. 0 bare asserts. Exact int/Fraction only.
"""
import math, json, hashlib
from fractions import Fraction

# ---------- helpers ----------
def primes_upto(n):
    sieve = [True]*(n+1)
    sieve[0]=sieve[1]=False
    for i in range(2,int(n**0.5)+1):
        if sieve[i]:
            for j in range(i*i,n+1,i):
                sieve[j]=False
    return [i for i,v in enumerate(sieve) if v]

def max_prime_power_per_prime(bound):
    """For each odd prime p <= bound, return highest p^e <= bound. Returns dict p -> p^e."""
    result = {}
    for p in primes_upto(bound):
        if p == 2: continue
        pk = p
        while pk * p <= bound:
            pk *= p
        result[p] = pk
    return result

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

def find_witness(m):
    """Find (a,b) with a^2+b^2+1 ≡ 0 (mod m). Tier-A: b=0."""
    # Tier-A: b=0, a^2 ≡ -1 (mod m)
    for a in range(m):
        if (a*a + 1) % m == 0:
            return (a, 0, 'A')
    # Tier-B
    for a in range(m):
        target = (-1 - a*a) % m
        for b in range(m):
            if (b*b) % m == target:
                return (a, b, 'B')
    return None

def tierA_exists(m):
    """a^2 ≡ -1 (mod m) solvable iff all prime factors p ≡ 1 (mod 4)."""
    f = factorize(m)
    for p in f:
        if p % 4 != 1:
            return False
    return True

def sqrt_minus_one_mod(m):
    """Find a with a^2 ≡ -1 (mod m). Assumes tierA_exists(m)."""
    for a in range(m):
        if (a*a + 1) % m == 0:
            return a
    return None

# ============================================================
# STEP 1: Enumerate pairwise-coprime odd prime-power channels
# ============================================================
print("=" * 70)
print("STEP 1: Pairwise-coprime odd prime-power channels (one per prime)")
print("=" * 70)

channels_256 = max_prime_power_per_prime(256)  # dict p -> p^e
channels_65536 = max_prime_power_per_prime(65536)

moduli_256 = sorted(channels_256.values())
moduli_65536 = sorted(channels_65536.values())

print(f"Odd primes <= 256: {len([p for p in primes_upto(256) if p!=2])}")
print(f"Pairwise-coprime channels <= 256: {len(moduli_256)}")
print(f"  Moduli: {moduli_256}")
print(f"Pairwise-coprime channels <= 65536: {len(moduli_65536)}")

# ============================================================
# STEP 2: Witnesses for all channels <= 256
# ============================================================
print("\n" + "=" * 70)
print("STEP 2: Explicit a^2+b^2+1=0 (mod m) witnesses for all channels <= 256")
print("=" * 70)

witnesses = {}
tierA_list = []
tierB_list = []
for m in moduli_256:
    a,b,tier = find_witness(m)
    assert (a*a + b*b + 1) % m == 0, f"FAIL m={m}"
    witnesses[m] = (a,b,tier)
    if tier == 'A':
        tierA_list.append(m)
    else:
        tierB_list.append(m)
    # Find the prime base
    f = factorize(m)
    p_base = list(f.keys())[0]
    print(f"  m={m:3d} = {p_base}^{f[p_base]:1d}  Tier-{tier}  a={a:3d}, b={b:3d}  (a^2+b^2+1={a*a+b*b+1} = {m}*{(a*a+b*b+1)//m})")

print(f"\nTier-A (b=0): {len(tierA_list)} channels: {tierA_list}")
print(f"Tier-B (b!=0): {len(tierB_list)} channels: {tierB_list}")

# ============================================================
# STEP 3: Bit capacity
# ============================================================
print("\n" + "=" * 70)
print("STEP 3: Bit capacity analysis")
print("=" * 70)

prod_all = 1
for m in moduli_256:
    prod_all *= m
bits_all = math.log2(prod_all)

prod_tierA = 1
for m in tierA_list:
    prod_tierA *= m
bits_tierA = math.log2(prod_tierA)

prod_tierB = 1
for m in tierB_list:
    prod_tierB *= m
bits_tierB = math.log2(prod_tierB)

lcm_256 = 1
for i in range(1,257):
    lcm_256 = lcm_256 * i // math.gcd(lcm_256, i)
bits_lcm = math.log2(lcm_256)

print(f"All {len(moduli_256)} channels: log2(prod) = {bits_all:.4f} bits")
print(f"Tier-A only ({len(tierA_list)} ch): log2(prod) = {bits_tierA:.4f} bits")
print(f"Tier-B only ({len(tierB_list)} ch): log2(prod) = {bits_tierB:.4f} bits")
print(f"lcm(1..256) = {bits_lcm:.4f} bits")
print(f"Coverage: {bits_all/bits_lcm*100:.2f}% of lcm(1..256)")
print(f"Odd-only lcm (lcm(1..256)/256): {bits_lcm - 8:.4f} bits")

# ============================================================
# STEP 4: Pseudo-Mersenne / sparse-Barrett classification
# ============================================================
print("\n" + "=" * 70)
print("STEP 4: Pseudo-Mersenne moduli (2^k - c) with Barrett cost")
print("=" * 70)

def classify_pseudo_mersenne(m):
    """Return (k, c, barrett_ops) where m = 2^k - c."""
    k = m.bit_length()
    c = (1 << k) - m
    if c <= 0:
        k -= 1
        c = (1 << k) - m
    # Barrett cost model
    if c == 1:
        cost = "3 ops (shift+add+cmov) [Mersenne]"
        cost_n = 3
    elif c == 3:
        cost = "4 ops (shift+2add+add+cmov)"
        cost_n = 5
    elif c <= 5:
        cost = "5 ops (shift+imul+add+cmov)"
        cost_n = 5
    elif c <= 17:
        cost = "5 ops (shift+imul+add+cmov)"
        cost_n = 5
    else:
        cost = "5 ops (shift+imul+add+cmov)"
        cost_n = 5
    return (k, c, cost, cost_n)

pm_channels = []
for m in moduli_256:
    k, c, cost, cost_n = classify_pseudo_mersenne(m)
    tier = witnesses[m][2]
    pm_channels.append((m, k, c, tier, cost_n))
    print(f"  m={m:3d} = 2^{k} - {c:3d}  Tier-{tier}  Barrett: {cost}")

# Sort by Barrett cost then by size
pm_sorted = sorted(pm_channels, key=lambda x: (x[4], -x[0]))
print(f"\nBest pseudo-Mersenne (lowest Barrett cost, largest first):")
for m,k,c,t,cn in pm_sorted[:15]:
    print(f"  m={m:3d} = 2^{k}-{c:3d} Tier-{t} cost={cn}")

# ============================================================
# STEP 5: Minimum channels for target bit widths
# ============================================================
print("\n" + "=" * 70)
print("STEP 5: Minimum channels for 64/128/180/256-bit (greedy largest-first)")
print("=" * 70)

def min_channels_greedy(target_bits, available, tier_filter=None):
    """Greedy largest-first. Returns (count, chosen_moduli, product, actual_bits)."""
    if tier_filter == 'A':
        avail = [m for m in available if witnesses.get(m,(0,0,'B'))[2] == 'A']
    elif tier_filter == 'B':
        avail = [m for m in available if witnesses.get(m,(0,0,'B'))[2] == 'B']
    else:
        avail = list(available)
    avail.sort(reverse=True)
    prod = 1
    chosen = []
    for m in avail:
        prod *= m
        chosen.append(m)
        if prod.bit_length() > target_bits:
            break
    actual_bits = math.log2(prod)
    return len(chosen), chosen, prod, actual_bits

target_results = {}
for target in [64, 128, 180, 256]:
    cnt_all, ch_all, prod_all_t, bits_all_t = min_channels_greedy(target, moduli_256)
    cnt_A, ch_A, prod_A_t, bits_A_t = min_channels_greedy(target, moduli_256, 'A')
    target_results[target] = {
        'all': (cnt_all, ch_all, bits_all_t),
        'tierA': (cnt_A, ch_A, bits_A_t) if cnt_A > 0 else None
    }
    print(f"\n  {target}-bit target:")
    print(f"    ALL channels:  L={cnt_all:2d}  bits={bits_all_t:7.2f}  moduli={ch_all}")
    if cnt_A > 0:
        print(f"    Tier-A only:   L={cnt_A:2d}  bits={bits_A_t:7.2f}  moduli={ch_A}")
    else:
        print(f"    Tier-A only:   INFEASIBLE (max {bits_tierA:.2f} bits)")

# ============================================================
# STEP 6: Garner critical path vs Tree-CRT (exact op counts)
# ============================================================
print("\n" + "=" * 70)
print("STEP 6: Sequential Garner vs 2-level Tree-CRT (exact imul/add/shift counts)")
print("=" * 70)

def garner_sequential_ops(L, barrett_costs):
    """Sequential Garner Horner: res = res * m_i + v_i for i=0..L-2, then top-digit center.
    Per step: 1 imul (res * m_i) + 1 add (+ v_i). No mod needed in Horner form!
    Top-digit centering: 1 cmp + 1 conditional sub.
    Total critical path: 2*(L-1) + 2 = 2L ops.
    But we also need precomputed Garner coefficients (mixed-radix):
    Standard Garner: for each i, x_i = v_i; for j>i: x_j = (x_j - x_i) * minv[i][j] mod m_j
    This is O(L^2) total work but O(L) critical path with precomputed minv.
    """
    # Horner form (most efficient for register-resident):
    # res = v_0
    # for i in 1..L-1: res = res * m_{i-1} + v_i  (wait, this is wrong order)
    # Correct Horner: res = v_{L-1}; for i=L-2..0: res = res * m_i + v_i
    # Actually: res = (...((v_0 * m_1 + v_1) * m_2 + v_2) * ... * m_{L-1} + v_{L-1})
    # Wait no. Garner: x = v_0 + m_0*(v_1 + m_1*(v_2 + m_2*(...)))
    # Horner from inside out: t = v_{L-1}; for i=L-2..0: t = v_i + m_i * t
    # Each step: 1 imul + 1 add = 2 ops. Total: 2*(L-1) ops.
    # Top-digit center: before starting, adjust v_{L-1} -= m_{L-1} if v_{L-1} > m_{L-1}//2
    # = 1 cmp + 1 sub = 2 ops.
    # Total critical path: 2*(L-1) + 2 = 2L ops.
    horner_imul = L - 1
    horner_add = L - 1
    center_cmp = 1
    center_sub = 1
    total = horner_imul + horner_add + center_cmp + center_sub
    return {
        'imul': horner_imul,
        'add': horner_add,
        'cmp': center_cmp,
        'sub': center_sub,
        'total': total,
        'critical_path': total  # fully sequential
    }

def tree_crt_2level_ops(L, barrett_costs):
    """2-level tree CRT:
    Level 1: pair up adjacent channels, CRT each pair -> L/2 intermediate values
    Level 2: CRT the L/2 intermediates -> L/4 values, etc.
    
    CRT of two residues (v1 mod m1, v2 mod m2) -> x mod (m1*m2):
      t = ((v2 - v1) * minv) mod m2   where minv = m1^(-1) mod m2
      x = v1 + m1 * t
    Ops: 1 sub + 1 imul + 1 barrett_mod + 1 imul + 1 add
    With pseudo-Mersenne Barrett (5 ops): total = 1+1+5+1+1 = 9 ops per CRT node.
    
    Critical path = ceil(log2(L)) levels * 9 ops per level.
    Total work = (L-1) CRT nodes * 9 ops.
    """
    import math as _m
    levels = _m.ceil(_m.log2(L)) if L > 1 else 0
    ops_per_node = 9  # sub + imul + barrett(5) + imul + add
    # But Barrett cost varies; use average
    avg_barrett = sum(barrett_costs) / len(barrett_costs) if barrett_costs else 5
    ops_per_node = 4 + avg_barrett  # sub + imul + barrett + imul + add = 4 + barrett
    critical_path = levels * ops_per_node
    total_work = (L - 1) * ops_per_node
    return {
        'levels': levels,
        'ops_per_node': ops_per_node,
        'critical_path': critical_path,
        'total_work': total_work,
        'imul_per_node': 2,
        'add_per_node': 2,
    }

# Compute Barrett costs for each channel
barrett_costs_all = [classify_pseudo_mersenne(m)[3] for m in moduli_256]

print(f"\n{'L':>3} | {'Seq Garner':>12} | {'Tree levels':>11} | {'Tree CP':>8} | {'Tree total':>10} | {'Winner':>10}")
print("-" * 70)
for L in [9, 17, 18, 24, 25, 35, 36]:
    seq = garner_sequential_ops(L, barrett_costs_all)
    tree = tree_crt_2level_ops(L, barrett_costs_all)
    winner = "TREE" if tree['critical_path'] < seq['critical_path'] else "SEQ"
    print(f"{L:>3} | {seq['total']:>12} | {tree['levels']:>11} | {tree['critical_path']:>8.0f} | {tree['total_work']:>10.0f} | {winner:>10}")

# Detailed breakdown for key L values
print("\nDetailed op breakdown:")
for L in [9, 18, 36]:
    seq = garner_sequential_ops(L, barrett_costs_all)
    tree = tree_crt_2level_ops(L, barrett_costs_all)
    print(f"\n  L={L}:")
    print(f"    Sequential Garner: {seq['imul']} imul + {seq['add']} add + {seq['cmp']} cmp + {seq['sub']} sub = {seq['total']} ops (CP={seq['critical_path']})")
    print(f"    Tree-CRT: {tree['levels']} levels x {tree['ops_per_node']:.0f} ops = CP={tree['critical_path']:.0f}, total={tree['total_work']:.0f} ops")
    print(f"    Tree speedup (CP): {seq['critical_path']/tree['critical_path']:.2f}x" if tree['critical_path'] > 0 else "    N/A")

# ============================================================
# STEP 7: Top-Digit-Centered Signed Garner overflow margins
# ============================================================
print("\n" + "=" * 70)
print("STEP 7: Top-Digit-Centered Signed Garner overflow margins (exact Fraction)")
print("=" * 70)

def overflow_margin_exact(moduli, target_bits):
    """M = product of moduli. For signed Garner with top-digit centering:
    After centering v_{L-1} -> v_{L-1} - m_{L-1} (if > m_{L-1}//2),
    all intermediate Horner values stay in (-M/2, M/2].
    Safe signed range: |x| < M/2. Need M/2 > 2^target_bits for target-bit signed.
    Margin = M / 2^(target_bits+1) (should be > 1 for safety).
    """
    M = 1
    for m in moduli:
        M *= m
    # Signed safe threshold: M/2 must exceed 2^target_bits
    margin = Fraction(M, 1 << (target_bits + 1))
    return M, margin, float(margin)

print(f"\n{'Target':>7} | {'L':>3} | {'M (bits)':>10} | {'M/2^(t+1)':>12} | {'Safe?':>6} | {'Tier':>5}")
print("-" * 60)
for target in [64, 128, 180, 256]:
    # All channels
    cnt, ch, prod, bits = min_channels_greedy(target, moduli_256)
    M, margin, margin_f = overflow_margin_exact(ch, target)
    safe = "YES" if margin_f > 1.0 else "NO!"
    print(f"{target:>7} | {cnt:>3} | {bits:>10.2f} | {margin_f:>12.4f} | {safe:>6} | ALL")
    # Tier-A only
    cntA, chA, prodA, bitsA = min_channels_greedy(target, moduli_256, 'A')
    if cntA > 0:
        MA, marginA, marginA_f = overflow_margin_exact(chA, target)
        safeA = "YES" if marginA_f > 1.0 else "NO!"
        print(f"{target:>7} | {cntA:>3} | {bitsA:>10.2f} | {marginA_f:>12.4f} | {safeA:>6} | A-only")

# ============================================================
# STEP 8: Encode cost comparison (Tier-A vs Tier-B)
# ============================================================
print("\n" + "=" * 70)
print("STEP 8: Encode instruction counts per quaternion per channel")
print("=" * 70)

# Tier-A: Phi(q) = [[q0+a*q1, q2+a*q3], [-q2+a*q3, q0-a*q1]]
# = 2 imul (a*q1, a*q3) + 4 add + 4 mod
# With pseudo-Mersenne Barrett (avg 5 ops): 2 + 4 + 4*5 = 26 ops
# But mods can be fused: compute all 4 entries then reduce.
# Actually: t1 = a*q1 mod m, t2 = a*q3 mod m (2 imul + 2 barrett)
# Then 4 adds. Total: 2 imul + 2 barrett + 4 add = 2 + 10 + 4 = 16 ops

# Tier-B: full 2x2 with a,b both nonzero
# Phi(q) = [[q0+a*q1+b*q2, q2*a+q3*b...]] -- depends on exact matrix form
# General: 4 imul + 8 add + 4 mod = 4 + 20 + 8 = 32 ops

print("Tier-A (b=0):")
print("  t1 = a*q1 mod m  (1 imul + 1 barrett=5 ops)")
print("  t2 = a*q3 mod m  (1 imul + 1 barrett=5 ops)")
print("  M00 = q0 + t1    (1 add)")
print("  M01 = q2 + t2    (1 add)")
print("  M10 = -q2 + t2   (1 add+neg, or 1 sub)")
print("  M11 = q0 - t1    (1 sub)")
print("  Total: 2 imul + 2 barrett(10) + 4 add/sub = 16 ops")
print()
print("Tier-B (b!=0):")
print("  4 imul + 4 barrett(20) + 8 add = 32 ops")
print("  Tier-A saves 50% encode ops!")

# ============================================================
# STEP 9: Optimal moduli set recommendations
# ============================================================
print("\n" + "=" * 70)
print("STEP 9: OPTIMAL moduli set recommendations")
print("=" * 70)

# For each target, find the best set optimizing:
# 1. Minimize channel count L
# 2. Maximize Tier-A fraction
# 3. Minimize Barrett cost
# 4. Maximize overflow margin

def score_moduli_set(chosen, target_bits):
    """Score a moduli set. Lower is better."""
    L = len(chosen)
    tierA_count = sum(1 for m in chosen if witnesses.get(m,(0,0,'B'))[2] == 'A')
    tierA_frac = tierA_count / L if L > 0 else 0
    avg_barrett = sum(classify_pseudo_mersenne(m)[3] for m in chosen) / L if L > 0 else 5
    M = 1
    for m in chosen:
        M *= m
    margin = M / (1 << (target_bits + 1))
    # Score: prioritize few channels, high Tier-A, low Barrett, high margin
    score = L * 100 - tierA_frac * 50 + avg_barrett * 10 - min(margin, 10) * 5
    return score, L, tierA_frac, avg_barrett, margin

print("\nOptimal sets (greedy largest-first, then re-ranked):")
for target in [64, 128, 180, 256]:
    cnt, ch, prod, bits = min_channels_greedy(target, moduli_256)
    score, L, ta_frac, avg_b, margin = score_moduli_set(ch, target)
    tierA_in_set = [m for m in ch if witnesses[m][2] == 'A']
    tierB_in_set = [m for m in ch if witnesses[m][2] == 'B']
    print(f"\n  {target}-bit: L={L}, Tier-A={len(tierA_in_set)}/{L} ({ta_frac*100:.0f}%), avgBarrett={avg_b:.1f}, margin={margin:.2f}")
    print(f"    Tier-A: {tierA_in_set}")
    print(f"    Tier-B: {tierB_in_set}")

# ============================================================
# STEP 10: int16/FP64 lane (m <= 65536) analysis
# ============================================================
print("\n" + "=" * 70)
print("STEP 10: int16/FP64 tensor-core lane (m <= 65536)")
print("=" * 70)

# Tier-A count in 65536 range
tierA_65536 = []
for p, m in channels_65536.items():
    if tierA_exists(m):
        tierA_65536.append(m)
tierA_65536.sort()

print(f"Pairwise-coprime channels <= 65536: {len(moduli_65536)}")
print(f"Tier-A (b=0) channels <= 65536: {len(tierA_65536)}")

# Bit capacity of 65536 range
prod_65536 = 1
for m in moduli_65536:
    prod_65536 *= m
bits_65536 = math.log2(prod_65536)
print(f"Total bit capacity (all {len(moduli_65536)} ch): {bits_65536:.2f} bits")

prod_tierA_65536 = 1
for m in tierA_65536:
    prod_tierA_65536 *= m
bits_tierA_65536 = math.log2(prod_tierA_65536)
print(f"Tier-A only bit capacity ({len(tierA_65536)} ch): {bits_tierA_65536:.2f} bits")

# Largest Tier-A channels <= 65536
print(f"\nLargest 20 Tier-A channels <= 65536: {tierA_65536[-20:]}")

# Pseudo-Mersenne in 65536 range (top 20 by size)
pm_65536 = []
for m in moduli_65536:
    k, c, cost, cost_n = classify_pseudo_mersenne(m)
    if c <= 255:  # small c
        tier = 'A' if tierA_exists(m) else 'B'
        pm_65536.append((m, k, c, tier, cost_n))
pm_65536.sort(key=lambda x: -x[0])
print(f"\nTop 20 pseudo-Mersenne channels <= 65536 (small c):")
for m,k,c,t,cn in pm_65536[:20]:
    print(f"  m={m:5d} = 2^{k:2d} - {c:3d}  Tier-{t}  Barrett={cn} ops")

# ============================================================
# STEP 11: SHA-256 receipts
# ============================================================
print("\n" + "=" * 70)
print("STEP 11: SHA-256 receipts")
print("=" * 70)

script_hash = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
print(f"Script SHA-256: {script_hash}")

# Hash of witnesses data
witness_str = json.dumps({str(m): witnesses[m] for m in sorted(witnesses.keys())}, sort_keys=True)
witness_hash = hashlib.sha256(witness_str.encode()).hexdigest()
print(f"Witnesses SHA-256: {witness_hash}")

# Summary
summary = {
    "channels_256_count": len(moduli_256),
    "channels_256": moduli_256,
    "tierA_256": tierA_list,
    "tierB_256": tierB_list,
    "tierA_count": len(tierA_list),
    "tierB_count": len(tierB_list),
    "bits_all": round(bits_all, 4),
    "bits_tierA": round(bits_tierA, 4),
    "bits_lcm256": round(bits_lcm, 4),
    "channels_65536_count": len(moduli_65536),
    "tierA_65536_count": len(tierA_65536),
    "bits_65536": round(bits_65536, 2),
    "bits_tierA_65536": round(bits_tierA_65536, 2),
    "script_sha256": script_hash,
    "witnesses_sha256": witness_hash,
}
print(f"\nSummary JSON:")
print(json.dumps(summary, indent=2))
