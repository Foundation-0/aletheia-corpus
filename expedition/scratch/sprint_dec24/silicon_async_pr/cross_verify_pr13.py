#!/usr/bin/env python3
"""Zero-shared-code independent cross-verification of PR#13 CSV claims.

Reads only the CSV/JSON data files. Shares no code with verify_tgem_swizzle_3digit.py.
"""
import csv, json, math, sys
from pathlib import Path

D = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/silicon_async_pr/wt_pr13/studies/m1max-apple7-tgem-swizzle-3digit/data")
failures = []

def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name} {detail}")
    if not cond:
        failures.append(name)

def load(name):
    with open(D / name) as f:
        return list(csv.DictReader(f))

bank_law = load("tgem_bank_law_apple7.csv")
reuse = load("tgem_reuse_sweep.csv")
aos_soa = load("tgem_silic0n12_aos_soa.csv")
grid = load("tgem_swizzle_grid.csv")
tiles = load("tgem_tile_kernels.csv")

# ---------- Claim 1: AoS 264B s=66w linear 1.996 TB/s, swizzles degrade 2.59x-10.04x ----------
# Filter for tput_repeat_ilp4 regime where metric_val is TB/s
aos = {r["swizzle"]: r for r in aos_soa
       if r["layout_name"] == "aos_264B_s66" and r["regime"] == "tput_repeat_ilp4"}
lin_tput = float(aos["linear"]["metric_val"])
check("AoS264 linear tput=1.996", abs(lin_tput - 1.996) < 0.001, f"got {lin_tput}")

ratios = {}
for sw in ("xor_2d", "xor_3d", "swizzle_3d_u16sub", "swizzle_3d_precomp"):
    t = float(aos[sw]["metric_val"])
    ratios[sw] = lin_tput / t
min_r = min(ratios.values())
max_r = max(ratios.values())
check("AoS264 swizzle degradation range 2.59x-10.04x",
      abs(min_r - 2.59) < 0.01 and abs(max_r - 10.04) < 0.01,
      f"min={min_r:.3f} max={max_r:.3f}")

# Also verify the ways_32_nobcast column: linear=2, xor_2d=16, xor_3d=32, swizzle_3d=8
ways = {sw: int(aos[sw]["ways_32_nobcast"]) for sw in ("linear", "xor_2d", "xor_3d", "swizzle_3d_u16sub")}
check("AoS264 ways: linear=2 xor_2d=16 xor_3d=32 swizzle_3d=8",
      ways["linear"] == 2 and ways["xor_2d"] == 16 and ways["xor_3d"] == 32 and ways["swizzle_3d_u16sub"] == 8,
      f"got {ways}")

# ---------- Claim 2: K1..K32 adjacent vs u32_s4/s8/s16 evenly spaced, 10.6%-21.7% gap ----------
bl = {r["case_name"]: r for r in bank_law}
gaps = []
for k, u in (("K4_nobcast_32uniq", "u32_s4"), ("K8_nobcast_32uniq", "u32_s8"), ("K16_nobcast_32uniq", "u32_s16")):
    k_us = float(bl[k]["med_gpu_ns"]) / 1000.0
    u_us = float(bl[u]["med_gpu_ns"]) / 1000.0
    gap = (k_us - u_us) / k_us * 100.0
    gaps.append(gap)
check("K-vs-u32 gap range 10.6%-21.7%",
      abs(min(gaps) - 10.6) < 0.1 and abs(max(gaps) - 21.7) < 0.1,
      f"min={min(gaps):.1f}% max={max(gaps):.1f}%")

# ---------- Claim 3: 16x512 rect_xor_2r vs swizzle_3d_precomp crossover ----------
r8 = {r["swizzle"]: r for r in reuse if r["tile_kernel"] == "tile_16x512_32kb" and r["rounds"] == "8"}
lin8 = float(r8["linear"]["med_gpu_us"])
sp8 = float(r8["swizzle_3d_precomp"]["med_gpu_us"])
rx8 = float(r8["rect_xor_2r"]["med_gpu_us"])
sp8_speedup = lin8 / sp8
rx8_speedup = lin8 / rx8
check("rounds=8 swizzle_3d_precomp=1.40x", abs(sp8_speedup - 1.40) < 0.01, f"got {sp8_speedup:.3f}")
check("rounds=8 rect_xor_2r=1.33x", abs(rx8_speedup - 1.33) < 0.01, f"got {rx8_speedup:.3f}")
check("rounds=8 crossover: precomp overtakes rect_xor", sp8_speedup > rx8_speedup,
      f"precomp={sp8_speedup:.3f} rect={rx8_speedup:.3f}")

t16 = {r["swizzle"]: r for r in tiles if r["tile_kernel"] == "tile_16x512_32kb"}
sp_speedup = float(t16["swizzle_3d_precomp"]["speedup_vs_linear"])
check("16x512 swizzle_3d_precomp=2.05x (tile_kernels)", abs(sp_speedup - 2.05) < 0.01, f"got {sp_speedup}")

for rd in ("2", "4"):
    rr = {r["swizzle"]: r for r in reuse if r["tile_kernel"] == "tile_16x512_32kb" and r["rounds"] == rd}
    sp_rd = float(rr["swizzle_3d_precomp"]["med_gpu_us"])
    rx_rd = float(rr["rect_xor_2r"]["med_gpu_us"])
    check(f"rounds={rd} rect_xor_2r leads precomp", rx_rd < sp_rd,
          f"rect={rx_rd:.1f}us precomp={sp_rd:.1f}us")

# ---------- Claim 4: 700/700 rows GPUPH P6 = 1296.0 MHz ----------
all_rows = bank_law + reuse + aos_soa + grid + tiles
total = len(all_rows)
locked = sum(1 for r in all_rows if r.get("ior_gpuph_mhz") == "1296.0" and r.get("ior_gpuph_p6_locked") == "1")
check("700/700 rows P6=1296.0 locked", total == 700 and locked == 700,
      f"total={total} locked={locked}")

# ---------- Claim 5: Bank-modulo algebra ---------=
# AoS 264B: s=66 words. gcd(66,32)=2 -> 2-way
g = math.gcd(66, 32)
check("gcd(66,32)=2", g == 2, f"got {g}")
ways_aos = g  # 32 lanes / (32/gcd) distinct banks = gcd ways
check("AoS264 s=66 -> 2-way", ways_aos == 2, f"got {ways_aos}-way")

# rect_xor_2r 16x512 column-pair enumeration (256 pairs)
# For each k in 0..255: 32 lanes, row=lane&15, col=k*2+(lane>>4)
# rect_xor_2r bank = (col ^ (row<<1)) & 31
# swizzle_3d bank = (x + 23*(x>>5) + 31*(x>>10)) & 31 where x = row*512 + col
rect_min_b, rect_max_w = 32, 0
d3_min_b, d3_max_w = 32, 0
for k in range(256):
    cr = [0] * 32
    c3 = [0] * 32
    for lane in range(32):
        row = lane & 15
        col = k * 2 + (lane >> 4)
        cr[(col ^ (row << 1)) & 31] += 1
        x = row * 512 + col
        c3[(x + 23 * (x >> 5) + 31 * (x >> 10)) & 31] += 1
    rect_min_b = min(rect_min_b, sum(1 for v in cr if v))
    rect_max_w = max(rect_max_w, max(cr))
    d3_min_b = min(d3_min_b, sum(1 for v in c3 if v))
    d3_max_w = max(d3_max_w, max(c3))

check("rect_xor_2r 16x512: min 32 banks, max 1-way",
      rect_min_b == 32 and rect_max_w == 1,
      f"min_banks={rect_min_b} max_ways={rect_max_w}")
check("swizzle_3d 16x512: min 18 banks, max 2-way",
      d3_min_b == 18 and d3_max_w == 2,
      f"min_banks={d3_min_b} max_ways={d3_max_w}")

# Cross-check against certs JSON
certs = json.loads((D / "tgem_swizzle_exact_certs.json").read_text())
t16cert = certs["tile_16x512_col_pair_256_enum"]
check("certs JSON matches enumeration",
      t16cert["rect_xor_2r_min_distinct_banks"] == rect_min_b
      and t16cert["rect_xor_2r_max_ways"] == rect_max_w
      and t16cert["swizzle_3d_min_distinct_banks"] == d3_min_b
      and t16cert["swizzle_3d_max_ways"] == d3_max_w,
      "JSON consistent with independent enumeration")

# ---------- Summary ----------
print()
if failures:
    print(f"VERDICT: PARTIAL ({len(failures)} failures: {failures})")
    sys.exit(1)
else:
    print("VERDICT: VERIFIED (all claims pass)")
    sys.exit(0)
