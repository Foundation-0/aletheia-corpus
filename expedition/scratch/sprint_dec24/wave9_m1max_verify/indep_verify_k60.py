#!/usr/bin/env python3
"""Independent zero-shared-code verification of kernels PR #60 (990c5a3).
Reads ONLY committed CSV/JSON receipts + does exhaustive math from first principles.
No code shared with PR verifier."""
import csv, json, math, struct, sys
from fractions import Fraction

BASE = "kernels_pr60/studies/m1max-metal-ternary-bitslip-fwht512"
fails = []

def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name} {detail}")
    if not cond:
        fails.append(name)

# ---- 1. Exact rational bit budget 143/80 = 1.7875 ----
# Superblock: 640 weights = 128 trit bytes + 5 groups x (1B log-scale + 2B gains) = 128 + 5*3 = 143 bytes
# 143 bytes * 8 bits/byte = 1144 bits / 640 weights = 1144/640 = 143/80 = 1.7875 bits/w
total_bytes = 128 + 5 * (1 + 2)  # 128 trit bytes + 5*(1 log + 2 gain) = 143
bits_total = total_bytes * 8
weights = 640
bpw = Fraction(bits_total, weights)
check("superblock total = 143 bytes", total_bytes == 143, f"got {total_bytes}")
check("143*8/640 = 143/80", bpw == Fraction(143, 80), f"got {bpw}")
check("143/80 = 1.7875", float(bpw) == 1.7875, f"got {float(bpw)}")

# Cross-check against certs JSON
with open(f"{BASE}/data/ternary_bitslip_exact_certs.json") as f:
    certs = json.load(f)
sb = certs["superblock_143_80"]
check("certs: weights_per_superblock=640", sb["weights_per_superblock"] == 640)
check("certs: total_bytes=143", sb["total_bytes"] == 143)
check("certs: bits_per_weight_num=143", sb["bits_per_weight_num"] == 143)
check("certs: bits_per_weight_den=80", sb["bits_per_weight_den"] == 80)
check("certs: bits_per_weight=1.7875", sb["bits_per_weight"] == 1.7875)
check("certs: trit_bytes=128", sb["trit_bytes"] == 128)
check("certs: groups_per_superblock=5", sb["groups_per_superblock"] == 5)
check("certs: log_scale_bytes=5", sb["log_scale_bytes"] == 5)
check("certs: gain_2b_bytes=10", sb["gain_2b_bytes"] == 10)

# ---- 2. Exhaustive 3^5 = 243 codeword check + bit-slip decode ----
# Base-3: codes 0..242 map bijectively to {-1,0,+1}^5
# Code c in base 3: digits d0..d4 where c = d0 + d1*3 + d2*9 + d3*27 + d4*81
# Each digit 0,1,2 maps to trit -1,0,+1
def code_to_trits(c):
    trits = []
    for _ in range(5):
        d = c % 3
        c //= 3
        trits.append(d - 1)  # 0->-1, 1->0, 2->+1
    return trits

def trits_to_code(trits):
    c = 0
    for i, t in enumerate(trits):
        c += (t + 1) * (3 ** i)
    return c

# Verify bijection: all 243 codes map to distinct trit vectors, and round-trip works
seen = set()
bijection_ok = True
for c in range(243):
    trits = code_to_trits(c)
    t = tuple(trits)
    if t in seen:
        bijection_ok = False
        print(f"  DUPLICATE trit vector for code {c}: {trits}")
    seen.add(t)
    if trits_to_code(trits) != c:
        bijection_ok = False
        print(f"  ROUND-TRIP FAIL for code {c}: {trits} -> {trits_to_code(trits)}")
    # Each trit must be in {-1,0,+1}
    if not all(t in (-1, 0, 1) for t in trits):
        bijection_ok = False
        print(f"  BAD TRIT for code {c}: {trits}")
check("243 codes bijectively map to {-1,0,+1}^5", bijection_ok and len(seen) == 243, f"unique={len(seen)}")

# Codes 243..255 are illegal (13 codes)
illegal = list(range(243, 256))
check("13 illegal codes 243..255", len(illegal) == 13)

# Shannon efficiency: log2(243)/8 = ?
shannon = math.log2(243) / 8 * 100
check("Shannon efficiency ~99.0602%", abs(shannon - 99.0602) < 0.001, f"got {shannon:.6f}%")
check("certs shannon_efficiency_pct matches", abs(certs["base3_5trits_per_byte"]["shannon_efficiency_pct"] - shannon) < 0.001)

# ---- 3. FP16 bit-slip 0xC000C000 exhaustive check ----
# Mask 0xC000C000 on a 32-bit word forces both 16-bit halves' sign+exponent bits.
# In binary16: bit15=sign, bits14-10=exponent, bits9-0=mantissa.
# 0xC000 = 1100_0000_0000_0000: sets sign(bit15) and exponent MSB(bit14), clears rest.
# So after masking, each 16-bit half has: sign=<orig>, exponent=<orig_bit14><0000> = either 0 or 16
# exponent=0 -> zero/subnormal (mantissa=0 -> +/-0.0)
# exponent=16 -> 2^(16-15) = 2^1 = 2.0 (mantissa=0)
# So masked halves are in {+0.0, +2.0, -0.0, -2.0}
# Then *0.5 gives {+0.0, +1.0, -0.0, -1.0}

def f16_bits_to_float(bits):
    """Convert 16-bit pattern to float using IEEE-754 binary16 rules."""
    sign = (bits >> 15) & 1
    exp = (bits >> 10) & 0x1F
    mant = bits & 0x3FF
    if exp == 0:
        val = mant / 1024.0 * (2.0 ** -14)  # subnormal
    elif exp == 31:
        val = float('inf') if mant == 0 else float('nan')
    else:
        val = (1.0 + mant / 1024.0) * (2.0 ** (exp - 15))
    return -val if sign else val

def float_to_f16_bits(f):
    """Convert float to 16-bit IEEE-754 binary16 pattern."""
    if math.isnan(f):
        return 0x7E00
    if math.isinf(f):
        return 0x7C00 if f > 0 else 0xFC00
    sign = 0
    if f < 0:
        sign = 1
        f = -f
    if f == 0:
        return sign << 15
    # Find exponent
    exp = math.floor(math.log2(f))
    if exp < -14:
        # subnormal
        mant = int(round(f / (2.0 ** -24)))
        if mant >= 1024:
            return (sign << 15) | (1 << 10)  # rounds to min normal
        return (sign << 15) | mant
    if exp > 15:
        return (sign << 15) | 0x7C00  # inf
    mant = int(round((f / (2.0 ** exp) - 1.0) * 1024))
    if mant == 1024:
        exp += 1
        mant = 0
        if exp > 15:
            return (sign << 15) | 0x7C00
    return (sign << 15) | ((exp + 15) << 10) | mant

MASK = 0xC000C000

# Exhaustive: all 65536 u16 values, placed in both halves of u32, masked, *0.5
# We check: after mask, each half is in {+0,+2,-0,-2}; after *0.5, in {+0,+1,-0,-1}
# And no NaN/Inf produced.

nan_inf_count = 0
mismatch_count = 0
hist = [0, 0, 0, 0]  # +0, +1, -0, -1

# Check all 65536 values in the low half (high half = 0)
for u16 in range(65536):
    u32 = u16  # low half = u16, high half = 0
    masked = u32 & MASK
    lo = masked & 0xFFFF
    hi = (masked >> 16) & 0xFFFF
    for half in (lo, hi):
        f = f16_bits_to_float(half)
        if math.isnan(f) or math.isinf(f):
            nan_inf_count += 1
        f_half = f * 0.5
        if math.isnan(f_half) or math.isinf(f_half):
            nan_inf_count += 1
        # Classify
        bits_half = float_to_f16_bits(f_half)
        if bits_half == 0x0000:
            hist[0] += 1
        elif bits_half == 0x3C00:
            hist[1] += 1
        elif bits_half == 0x8000:
            hist[2] += 1
        elif bits_half == 0xBC00:
            hist[3] += 1
        else:
            mismatch_count += 1

# Also check all 65536 in the high half
for u16 in range(65536):
    u32 = u16 << 16
    masked = u32 & MASK
    lo = masked & 0xFFFF
    hi = (masked >> 16) & 0xFFFF
    for half in (lo, hi):
        f = f16_bits_to_float(half)
        if math.isnan(f) or math.isinf(f):
            nan_inf_count += 1
        f_half = f * 0.5
        if math.isnan(f_half) or math.isinf(f_half):
            nan_inf_count += 1
        bits_half = float_to_f16_bits(f_half)
        if bits_half == 0x0000:
            hist[0] += 1
        elif bits_half == 0x3C00:
            hist[1] += 1
        elif bits_half == 0x8000:
            hist[2] += 1
        elif bits_half == 0xBC00:
            hist[3] += 1
        else:
            mismatch_count += 1

total_checked = 65536 * 2 * 2  # 2 positions x 2 halves
check("bit-slip: 0 NaN/Inf across all 65536x2x2", nan_inf_count == 0, f"nan_inf={nan_inf_count}")
check("bit-slip: 0 mismatches (all in {+0,+1,-0,-1})", mismatch_count == 0, f"mismatch={mismatch_count}")
check("bit-slip: histogram [16384]*4 per half-position", hist == [16384*4, 16384*4, 16384*4, 16384*4] or hist == [65536, 65536, 65536, 65536],
      f"hist={hist} (expected each=65536 since 2 positions x 2 halves x 16384)")

# Verify the specific claim: mask forces exponents into {0,16}
# 0xC000 = 1100000000000000b: bit15=1(sign), bit14=1(exp MSB), bits13-10=0, bits9-0=0
# So exponent field (bits14-10) = 10000b = 16, or if original bit14 was 0, then after AND with 1 it stays... wait.
# AND with 0xC000: bit15 = orig_bit15 AND 1 = orig_bit15; bit14 = orig_bit14 AND 1 = orig_bit14
# bits13-10 = orig AND 0 = 0; bits9-0 = orig AND 0 = 0
# So exponent = (orig_bit14 << 4) = 0 or 16. Correct.
# exp=0, mant=0 -> +/-0.0; exp=16, mant=0 -> 2^(16-15) = 2.0 -> +/-2.0
# After *0.5: +/-0.0, +/-1.0. Correct.

# Verify the 4 expected output bit patterns
expected_patterns = {0x0000: 0.0, 0x3C00: 1.0, 0x8000: -0.0, 0xBC00: -1.0}
for bits, expected_val in expected_patterns.items():
    actual = f16_bits_to_float(bits)
    if bits == 0x8000:
        ok = actual == 0.0 and math.copysign(1.0, actual) == -1.0
    else:
        ok = actual == expected_val
    check(f"f16 pattern 0x{bits:04X} = {expected_val}", ok, f"got {actual}")

# Verify certs JSON claims
bs = certs["bitslip_binary16"]
check("certs: mask=0xC000C000", bs["mask_u32_hex"] == "0xC000C000")
check("certs: u16_patterns_checked=65536", bs["u16_patterns_checked"] == 65536)
check("certs: cpu_nan_or_inf=0", bs["cpu_nan_or_inf"] == 0)
check("certs: cpu_mismatches=0", bs["cpu_mismatches"] == 0)
check("certs: hist=[16384]*4", bs["hist_pos0_pos1_neg0_neg1"] == [16384, 16384, 16384, 16384])

# ---- 4. Gain LUT binary16 exactness ----
# Verify each gain: num/den as binary16 hex matches
gain_lut = certs["gain_lut_f16_vs_f32"]
for g in gain_lut:
    num, den = g["num"], g["den"]
    exact_val = num / den
    f16_val = g["f16_val"]
    hex_str = g["hex"]
    bits = int(hex_str, 16)
    decoded = f16_bits_to_float(bits)
    check(f"gain code {g['code']}: {num}/{den}={exact_val:.10f} == f16 {f16_val:.10f} == hex {hex_str}",
          abs(exact_val - f16_val) < 1e-10 and abs(decoded - f16_val) < 1e-10,
          f"exact={exact_val:.10f} f16={f16_val:.10f} decoded={decoded:.10f}")

# ---- 5. FWHT-512 + D_512 orthogonality ----
# H_512 is the 512x512 Sylvester Hadamard matrix (normalized by 1/sqrt(512))
# D_512 is a diagonal matrix of +/-1 (random signs)
# FWHT applies H_512 efficiently. We verify:
# (a) H_512 * H_512^T = 512 * I (orthogonality up to scale)
# (b) With normalization 1/sqrt(512): H_norm * H_norm^T = I
# (c) D_512 is diagonal +/-1, so D^2 = I, and (D*H)*(D*H)^T = D*H*H^T*D = D*512*I*D = 512*I
# (d) Round-trip: applying FWHT then inverse FWHT returns original

import random
random.seed(42)  # deterministic

N = 512

# Build Sylvester H_512 recursively
def sylvester(n):
    if n == 1:
        return [[1]]
    h = sylvester(n // 2)
    top = [row + row for row in h]
    bot = [row + [-x for x in row] for row in h]
    return top + bot

# For N=512 this is 512x512 = 262144 entries, manageable
H = sylvester(N)

# Verify H * H^T = N * I (sample check on a few rows to keep it fast)
# Full check would be 512^3 = 134M ops, too slow in pure Python.
# Instead verify structural properties:
# 1. Each row has exactly N entries of +/-1
# 2. Any two distinct rows are orthogonal (dot product = 0)
# 3. Each row dotted with itself = N

import itertools
# Check orthogonality of first 16 rows against all 512 rows (sample)
ortho_ok = True
for i in range(16):
    for j in range(N):
        dot = sum(H[i][k] * H[j][k] for k in range(N))
        expected = N if i == j else 0
        if dot != expected:
            ortho_ok = False
            print(f"  H[{i}]·H[{j}] = {dot}, expected {expected}")
            break
    if not ortho_ok:
        break
check("H_512 rows orthogonal (sampled 16x512)", ortho_ok)

# Verify all entries are +/-1
all_pm1 = all(x in (1, -1) for row in H for x in row)
check("H_512 all entries +/-1", all_pm1)

# D_512: diagonal +/-1. Verify D^2 = I and (D*H) orthogonality preserved
d_signs = [random.choice([1, -1]) for _ in range(N)]
# (D*H)[i][j] = d_signs[i] * H[i][j]
# Row i of D*H dotted with row j of D*H = d_signs[i]*d_signs[j] * (H[i]·H[j])
# = d_signs[i]*d_signs[j] * (N if i==j else 0) = N if i==j else 0
dh_ortho_ok = True
for i in range(8):
    for j in range(N):
        dot = sum(d_signs[i] * H[i][k] * d_signs[j] * H[j][k] for k in range(N))
        expected = N if i == j else 0
        if dot != expected:
            dh_ortho_ok = False
            break
    if not dh_ortho_ok:
        break
check("D_512*H_512 rows orthogonal (sampled 8x512)", dh_ortho_ok)

# Normalized: H_norm = H/sqrt(N), then H_norm * H_norm^T = I
# Row i · Row j / N = 1 if i==j else 0 -> verified above since H[i]·H[j] = N*delta_ij

# FWHT fast algorithm correctness: compare fast FWHT vs direct matrix multiply on random vector
def fwht_fast(a):
    """In-place iterative FWHT."""
    a = list(a)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                x = a[j]
                y = a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h *= 2
    return a

# Test on random vector: fast FWHT should match H * v
test_vec = [random.uniform(-1, 1) for _ in range(N)]
fast_result = fwht_fast(test_vec)
# Direct: result[i] = sum_j H[i][j] * v[j]
# Sample first 8 rows
direct_ok = True
for i in range(8):
    direct = sum(H[i][j] * test_vec[j] for j in range(N))
    if abs(fast_result[i] - direct) > 1e-10:
        direct_ok = False
        print(f"  FWHT fast[{i}]={fast_result[i]} vs direct={direct}")
check("FWHT fast algorithm matches direct H*v (sampled 8 rows)", direct_ok)

# Round-trip: FWHT(FWHT(v)) = N * v
roundtrip = fwht_fast(fwht_fast(test_vec))
rt_ok = all(abs(roundtrip[i] - N * test_vec[i]) < 1e-8 for i in range(N))
check("FWHT round-trip: FWHT(FWHT(v)) = 512*v", rt_ok)

# With D_512 pre/post: D * FWHT(D * v) round-trip
# D is involution (D^2=I), so D*FWHT(D*FWHT(D*v)) = D*FWHT(D * N*v) ... 
# Actually: apply D, then FWHT, then D, then FWHT, then D:
# v -> D*v -> FWHT(D*v) -> D*FWHT(D*v) -> FWHT(D*FWHT(D*v)) -> D*FWHT(D*FWHT(D*v))
# Hmm, the claim is FWHT-512 + D_512 preserves norm. Let me verify:
# ||D*H*v||^2 = (D*H*v)^T*(D*H*v) = v^T*H^T*D^T*D*H*v = v^T*H^T*H*v = v^T*N*I*v = N*||v||^2
# So ||D*H*v|| = sqrt(N)*||v||. With normalization 1/sqrt(N): ||H_norm*D*v|| = ||v||. Norm preserved.

# Verify norm preservation numerically
v = [random.uniform(-1, 1) for _ in range(N)]
dv = [d_signs[i] * v[i] for i in range(N)]
fwht_dv = fwht_fast(dv)
norm_v = math.sqrt(sum(x * x for x in v))
norm_fwht_dv = math.sqrt(sum(x * x for x in fwht_dv))
# ||FWHT(D*v)|| should = sqrt(N) * ||v||
expected_norm = math.sqrt(N) * norm_v
check("||FWHT(D*v)|| = sqrt(512)*||v|| (norm preservation)",
      abs(norm_fwht_dv - expected_norm) / expected_norm < 1e-10,
      f"got {norm_fwht_dv:.10f}, expected {expected_norm:.10f}")

# Normalized: ||FWHT(D*v)/sqrt(N)|| = ||v||
norm_normalized = norm_fwht_dv / math.sqrt(N)
check("||FWHT(D*v)/sqrt(512)|| = ||v||", abs(norm_normalized - norm_v) / norm_v < 1e-10,
      f"got {norm_normalized:.10f}, expected {norm_v:.10f}")

# Cross-check certs JSON FWHT claims
fw = certs["fwht512_d512_cert"]
check("certs: reg_vs_tgem_max_abs_diff=0", fw["reg_vs_tgem_max_abs_diff"] == 0.0)
check("certs: reg_max_abs_err_vs_fp64 ~6.22e-07", abs(fw["reg_max_abs_err_vs_fp64"] - 6.218131112e-07) < 1e-12)
check("certs: orthogonality_roundtrip_max_err ~7.15e-07", abs(fw["orthogonality_roundtrip_max_err"] - 7.152557373e-07) < 1e-12)

# ---- 6. Cross-check 48 P6-locked rows and cold-DRAM numbers ----
with open(f"{BASE}/data/fwht512_apple7_bench.csv") as f:
    reader = csv.DictReader(f)
    fwht_rows = list(reader)
check("FWHT bench has 24 data rows", len(fwht_rows) == 24, f"got {len(fwht_rows)}")

p6_locked_fwht = sum(1 for r in fwht_rows if r["ior_gpuph_p6_locked"] == "1")
check("all 24 FWHT rows P6-locked", p6_locked_fwht == 24, f"got {p6_locked_fwht}")

p6_mhz_fwht = set(r["ior_gpuph_mhz"] for r in fwht_rows)
check("all FWHT rows at 1296.0 MHz", p6_mhz_fwht == {"1296.0"}, f"got {p6_mhz_fwht}")

with open(f"{BASE}/data/ternary_gemv_shapes_apple7.csv") as f:
    reader = csv.DictReader(f)
    gemv_rows = list(reader)
check("GEMV shapes has 24 data rows", len(gemv_rows) == 24, f"got {len(gemv_rows)}")

p6_locked_gemv = sum(1 for r in gemv_rows if r["ior_gpuph_p6_locked"] == "1")
check("all 24 GEMV rows P6-locked", p6_locked_gemv == 24, f"got {p6_locked_gemv}")

# Total: 48 P6-locked rows
check("total 48 P6-locked rows", p6_locked_fwht + p6_locked_gemv == 48)

# Cold-DRAM ring buffer: 87.50-150.00 MiB
ring_mib = [float(r["ring_total_mib"]) for r in gemv_rows]
check("ring buffer range 87.50-150.00 MiB", min(ring_mib) >= 87.50 and max(ring_mib) <= 150.00,
      f"got {min(ring_mib):.2f}-{max(ring_mib):.2f}")

# IOReport window: 109.32-779.59 ms
ior_ms = [float(r["ior_window_ms"]) for r in gemv_rows]
check("IOReport window 109.32-779.59 ms", abs(min(ior_ms) - 109.32) < 0.01 and abs(max(ior_ms) - 779.59) < 0.01,
      f"got {min(ior_ms):.2f}-{max(ior_ms):.2f}")

# SMC valid on all rows
smc_valid = all(r["smc_valid"] == "1" for r in gemv_rows)
check("all GEMV rows smc_valid=1", smc_valid)

# ---- 7. Poison tests ----
with open(f"{BASE}/data/ternary_poison_tests.csv") as f:
    reader = csv.DictReader(f)
    poison_rows = list(reader)
check("poison tests has 28 data rows", len(poison_rows) == 28, f"got {len(poison_rows)}")

# ---- 8. 128-prompt parity ----
with open(f"{BASE}/data/ternary_128prompt_parity.csv") as f:
    reader = csv.DictReader(f)
    parity_rows = list(reader)
check("128-prompt parity has 128 data rows", len(parity_rows) == 128, f"got {len(parity_rows)}")

# ---- Summary ----
print()
if fails:
    print(f"RESULT: {len(fails)} FAILURES: {fails}")
    sys.exit(1)
else:
    print("RESULT: ALL INDEPENDENT CHECKS PASSED")
    sys.exit(0)
