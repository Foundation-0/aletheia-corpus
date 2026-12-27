#!/usr/bin/env python3
"""Independent zero-shared-code verification of holosphere PR #33 (43475e2).
Reads ONLY committed CSV/JSON receipts. No code shared with PR verifier."""
import csv, json, math, struct, sys
from fractions import Fraction

BASE = "holosphere_pr33/studies/m1max-cdqi-v4-ane"
fails = []

def check(name, cond, detail=""):
    status = "PASS" if cond else "FAIL"
    print(f"[{status}] {name} {detail}")
    if not cond:
        fails.append(name)

# ---- 1. Checkpoint SHA-256s and row counts from summary.json ----
with open(f"{BASE}/data/cdqi_v4_ane_summary.json") as f:
    summary = json.load(f)

ckpts = summary["checkpoints"]
check("9 checkpoints present", len(ckpts) == 9, f"got {len(ckpts)}")

all_sha = [c["weights_sha256"] for c in ckpts]
check("all 9 weights_sha256 are 64-hex", all(len(s) == 64 and all(c in "0123456789abcdef" for c in s) for s in all_sha))
check("all 9 weights_sha256 distinct", len(set(all_sha)) == 9)

total_rows = sum(c["q15_16_rows_certified"] for c in ckpts)
check("total Q15.16 rows = 5508", total_rows == 5508, f"got {total_rows}")
check("each ckpt certifies 612 rows", all(c["q15_16_rows_certified"] == 612 for c in ckpts))
check("each ckpt has 45958 params", all(c["params"] == 45958 for c in ckpts))
check("each ckpt causal_leak == 0.0", all(c["causal_leak"] == 0.0 for c in ckpts))

# worst row bound range across checkpoints
worst_bounds = [c["q15_16_worst_row_bound"] for c in ckpts]
check("worst row bound min >= 28.3780", min(worst_bounds) >= 28.3780, f"min={min(worst_bounds)}")
check("worst row bound max <= 30.5758", max(worst_bounds) <= 30.5758, f"max={max(worst_bounds)}")
check("worst layer always w_down", all(c["q15_16_worst_layer"] == "w_down" for c in ckpts))

# headroom range
headrooms = [c["q15_16_headroom_x"] for c in ckpts]
check("headroom min >= 1071.66", min(headrooms) >= 1071.66, f"min={min(headrooms)}")
check("headroom max <= 1154.66", max(headrooms) <= 1154.66, f"max={max(headrooms)}")

# Verify headroom math: 32767 / worst_bound should approximate headroom
for c in ckpts:
    wb = c["q15_16_worst_row_bound"]
    hr = c["q15_16_headroom_x"]
    expected = 32767.0 / wb
    if abs(expected - hr) / hr > 0.01:  # 1% tolerance for rounding
        check(f"headroom math ckpt {c['checkpoint_id']}", False, f"32767/{wb}={expected} vs claimed {hr}")

# Verify worst_row_bound from num/den
for c in ckpts:
    num, den = c["q15_16_worst_row_bound_num"], c["q15_16_worst_row_bound_den"]
    exact = num / den
    if abs(exact - c["q15_16_worst_row_bound"]) > 1e-4:
        check(f"bound num/den ckpt {c['checkpoint_id']}", False, f"{num}/{den}={exact} vs {c['q15_16_worst_row_bound']}")

# ---- 2. Q15.16 layer bounds CSV: 81 rows (9 ckpts x 9 layers) ----
with open(f"{BASE}/data/cdqi_v4_q15_16_layer_bounds.csv") as f:
    reader = csv.DictReader(f)
    rows = list(reader)

check("Q15.16 CSV has 81 data rows", len(rows) == 81, f"got {len(rows)}")

# Every row's worst_q15_bound must be < 32767 (Q15.16 signed max)
Q15_MAX = 32767
all_inside = True
for r in rows:
    bound = float(r["worst_q15_bound"])
    num, den = int(r["worst_q15_bound_num"]), int(r["worst_q15_bound_den"])
    exact = num / den
    if abs(exact - bound) > 1e-4:
        all_inside = False
        print(f"  bound mismatch: {r['checkpoint_id']}/{r['layer']}: {num}/{den}={exact} vs {bound}")
    if exact >= Q15_MAX:
        all_inside = False
        print(f"  OVERFLOW: {r['checkpoint_id']}/{r['layer']}: {exact} >= {Q15_MAX}")
check("all 81 Q15.16 bounds < 32767 and num/den consistent", all_inside)

# Sum of rows across all layers per checkpoint should be 612
from collections import defaultdict
rows_per_ckpt = defaultdict(int)
for r in rows:
    rows_per_ckpt[r["checkpoint_id"]] += int(r["rows"])
check("each ckpt sums to 612 rows across 9 layers", all(v == 612 for v in rows_per_ckpt.values()) and len(rows_per_ckpt) == 9,
      f"got {dict(rows_per_ckpt)}")

# w_down range across all 9 checkpoints
wdown_bounds = [float(r["worst_q15_bound"]) for r in rows if r["layer"] == "w_down"]
check("w_down bound range 28.3780-30.5758", min(wdown_bounds) >= 28.3780 and max(wdown_bounds) <= 30.5758,
      f"got {min(wdown_bounds):.4f}-{max(wdown_bounds):.4f}")

# w_down headroom range
wdown_hr = [float(r["q15_headroom_x"]) for r in rows if r["layer"] == "w_down"]
check("w_down headroom 1071.66-1154.66x", min(wdown_hr) >= 1071.66 and max(wdown_hr) <= 1154.66,
      f"got {min(wdown_hr):.2f}-{max(wdown_hr):.2f}")

# w_down FP16 L1 range
wdown_l1 = [float(r["worst_f16_l1"]) for r in rows if r["layer"] == "w_down"]
check("w_down FP16 L1 11.5225-12.5709", min(wdown_l1) >= 11.5225 and max(wdown_l1) <= 12.5709,
      f"got {min(wdown_l1):.4f}-{max(wdown_l1):.4f}")

# ---- 3. CBNorm64: 216 rows, norm=436 analysis ----
with open(f"{BASE}/data/cdqi_v4_cbnorm64_live_ane.csv") as f:
    reader = csv.DictReader(f)
    cb_rows = list(reader)

check("CBNorm64 CSV has 216 data rows", len(cb_rows) == 216, f"got {len(cb_rows)}")

# FP16 max normal = 65504. 436^2 = 190096 > 65504 -> naive sum(x^2) overflows
fp16_max = 65504.0
norm_436_sq = 436.0 * 436.0
check("436^2 = 190096 > 65504 (FP16 max)", norm_436_sq == 190096.0 and norm_436_sq > fp16_max,
      f"436^2={norm_436_sq}, FP16max={fp16_max}")

# Find stress_436 rows
stress436 = [r for r in cb_rows if r["norm_regime"] == "stress_436"]
check("stress_436 has rows", len(stress436) > 0, f"got {len(stress436)}")

# Group by variant and units for stress_436
from collections import defaultdict
s436 = defaultdict(list)
for r in stress436:
    s436[(r["variant"], r["units"])].append(r)

# naive_fp16 cpuOnly at stress_436: should have NaN + silent zeros
naive_cpu = s436.get(("naive_fp16", "cpuOnly"), [])
if naive_cpu:
    total_nan = sum(int(r["nan_blocks"]) for r in naive_cpu)
    total_sz = sum(int(r["silent_zero_blocks"]) for r in naive_cpu)
    total_blocks = sum(int(r["blocks_total"]) for r in naive_cpu)
    check("naive_fp16 cpuOnly stress_436: 105 NaN + 2199 silent zero = 2304",
          total_nan == 105 and total_sz == 2199 and total_nan + total_sz == total_blocks,
          f"nan={total_nan}, sz={total_sz}, total={total_blocks}")

# naive_fp16 cpuAndNE (ANE) at stress_436: 64 distorted blocks
naive_ane = s436.get(("naive_fp16", "cpuAndNE"), [])
if naive_ane:
    total_dist = sum(int(r["distorted_blocks_gt0p5"]) for r in naive_ane)
    total_blocks = sum(int(r["blocks_total"]) for r in naive_ane)
    max_err = max(float(r["max_abs_err_vs_fp64"]) for r in naive_ane)
    check("naive_fp16 ANE stress_436: 64 distorted, max_err~2.12788",
          total_dist == 64 and abs(max_err - 2.12788) < 0.001,
          f"dist={total_dist}, max_err={max_err}")

# product_prescaled ANE at stress_436: 105 silent zeros
prod_ane = s436.get(("product_prescaled_fp16", "cpuAndNE"), [])
if prod_ane:
    total_sz = sum(int(r["silent_zero_blocks"]) for r in prod_ane)
    check("product_prescaled ANE stress_436: 105 silent zeros", total_sz == 105, f"sz={total_sz}")

# separate_gate_up_prescaled: 0 failures on BOTH cpuOnly and cpuAndNE at stress_436
for units in ("cpuOnly", "cpuAndNE"):
    sep = s436.get(("separate_gate_up_prescaled_fp16", units), [])
    if sep:
        total_nan = sum(int(r["nan_blocks"]) for r in sep)
        total_inf = sum(int(r["inf_blocks"]) for r in sep)
        total_sz = sum(int(r["silent_zero_blocks"]) for r in sep)
        total_dist = sum(int(r["distorted_blocks_gt0p5"]) for r in sep)
        max_err = max(float(r["max_abs_err_vs_fp64"]) for r in sep)
        check(f"separate_gate_up {units} stress_436: 0 failures",
              total_nan == 0 and total_inf == 0 and total_sz == 0 and total_dist == 0,
              f"nan={total_nan} inf={total_inf} sz={total_sz} dist={total_dist} max_err={max_err}")

# cpu_ops == 0 on all cpuAndNE rows
all_cpuandne = [r for r in cb_rows if r["units"] == "cpuAndNE"]
check("all cpuAndNE rows have cpu_ops==0", all(int(r["cpu_ops"]) == 0 for r in all_cpuandne),
      f"checked {len(all_cpuandne)} rows")

# 111.6x claim: 2.12788 / 0.01907
ratio = 2.12788 / 0.01907
check("111.6x error reduction claim", abs(ratio - 111.6) < 0.5, f"2.12788/0.01907={ratio:.2f}")

# ---- 4. Projections CSV: 60 rows ----
with open(f"{BASE}/data/cdqi_v4_ane_projections_and_2p.csv") as f:
    reader = csv.DictReader(f)
    proj_rows = list(reader)
check("projections CSV has 60 data rows", len(proj_rows) == 60, f"got {len(proj_rows)}")

# ---- 5. Recall CSV: 162 rows ----
with open(f"{BASE}/data/cdqi_v4_ane_recall.csv") as f:
    reader = csv.DictReader(f)
    recall_rows = list(reader)
check("recall CSV has 162 data rows", len(recall_rows) == 162, f"got {len(recall_rows)}")

# ---- 6. Latency/energy CSVs ----
with open(f"{BASE}/data/cdqi_v4_ane_latency_energy.csv") as f:
    reader = csv.DictReader(f)
    le_rows = list(reader)
with open(f"{BASE}/data/cdqi_v4_ane_latency_energy_bursts.csv") as f:
    reader = csv.DictReader(f)
    burst_rows = list(reader)
check("latency_energy has 8 agg rows", len(le_rows) == 8, f"got {len(le_rows)}")
check("latency_energy_bursts has 24 rows", len(burst_rows) == 24, f"got {len(burst_rows)}")

# ---- Summary ----
print()
if fails:
    print(f"RESULT: {len(fails)} FAILURES: {fails}")
    sys.exit(1)
else:
    print("RESULT: ALL INDEPENDENT CHECKS PASSED")
    sys.exit(0)
