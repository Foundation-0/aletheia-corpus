#!/usr/bin/env python3
"""Analyze HF navier-stokes-certificate topology from 24 MiB range-stream prefix."""
import hashlib, json, os, sys
from collections import Counter, defaultdict

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0"
EXTRACT = f"{BASE}/hf_cert_sample/extracted_head24m"

results = {}

# === 1. Parse SHA256SUMS (all ~80,670 entries) ===
sha_path = f"{EXTRACT}/alpha1/SHA256SUMS"
entries = []
with open(sha_path, "r") as f:
    for line in f:
        line = line.rstrip("\n")
        if not line:
            continue
        parts = line.split("  ", 1)
        if len(parts) == 2:
            h, path = parts
        else:
            parts = line.split(" ", 1)
            h, path = parts[0], parts[1] if len(parts) > 1 else ""
        entries.append({"sha256": h, "path": path})

total_files = len(entries)
results["sha256sums_total_entries"] = total_files

# Top-level directory breakdown
top_level = Counter()
second_level = Counter()
extensions = Counter()
for e in entries:
    p = e["path"]
    parts = p.split("/")
    if len(parts) >= 1:
        top_level[parts[0]] += 1
    if len(parts) >= 2:
        second_level["/".join(parts[:2])] += 1
    if len(parts) >= 1:
        fname = parts[-1]
        if "." in fname:
            ext = fname.rsplit(".", 1)[-1]
            extensions[ext] += 1
        else:
            extensions["(none)"] += 1

results["top_level_dirs"] = dict(top_level.most_common(30))
results["second_level_dirs"] = dict(second_level.most_common(50))
results["extensions"] = dict(extensions.most_common(30))

# Stage correspondence: look for stage-like patterns
stage_patterns = defaultdict(int)
for e in entries:
    p = e["path"]
    for i, part in enumerate(p.split("/")):
        if part.startswith("stage") or part.startswith("Step") or part.startswith("step"):
            stage_patterns[part] += 1
results["stage_patterns"] = dict(stage_patterns)

# Count subdirectory structure under alpha1/
alpha1_subdirs = Counter()
for e in entries:
    p = e["path"]
    if p.startswith("alpha1/"):
        rest = p[len("alpha1/"):]
        parts = rest.split("/")
        if len(parts) >= 1:
            alpha1_subdirs[parts[0]] += 1
results["alpha1_subdirs"] = dict(alpha1_subdirs.most_common(40))

# === 2. Parse block_options.json ===
bo_path = f"{EXTRACT}/alpha1/count/block_options.json"
with open(bo_path) as f:
    block_options = json.load(f)
results["block_options"] = block_options

# === 3. Parse booking_rectangles.json ===
br_path = f"{EXTRACT}/alpha1/count/booking_rectangles.json"
with open(br_path) as f:
    booking = json.load(f)
results["booking_rectangles_keys"] = list(booking.keys())
# Count total rectangle entries
total_rects = 0
for k, v in booking.items():
    if isinstance(v, dict):
        for k2, v2 in v.items():
            if isinstance(v2, dict):
                for k3, v3 in v2.items():
                    if isinstance(v3, list):
                        total_rects += len(v3)
            elif isinstance(v2, list):
                total_rects += len(v2)
results["booking_rectangles_total_entries"] = total_rects
results["booking_rectangles_sample"] = json.dumps(booking, indent=2)[:2000]

# === 4. Parse cells.json ===
cells_path = f"{EXTRACT}/alpha1/count/cells.json"
with open(cells_path) as f:
    cells = json.load(f)
results["cells_type"] = type(cells).__name__
if isinstance(cells, dict):
    results["cells_keys"] = list(cells.keys())[:20]
    results["cells_count"] = len(cells)
    # Sample first entry
    for k in list(cells.keys())[:3]:
        results[f"cells_sample_{k}"] = json.dumps(cells[k])[:500]
elif isinstance(cells, list):
    results["cells_count"] = len(cells)
    results["cells_sample"] = json.dumps(cells[:3], indent=2)[:1000]

# === 5. Parse elimination_order.json ===
eo_path = f"{EXTRACT}/alpha1/count/elimination_order.json"
with open(eo_path) as f:
    elim = json.load(f)
results["elimination_order_type"] = type(elim).__name__
if isinstance(elim, list):
    results["elimination_order_count"] = len(elim)
    results["elimination_order_sample"] = elim[:10]
elif isinstance(elim, dict):
    results["elimination_order_keys"] = list(elim.keys())[:20]

# === 6. Parse errors.json (first chunk only, it's 15 MB) ===
err_path = f"{EXTRACT}/alpha1/count/errors.json"
with open(err_path) as f:
    errors = json.load(f)
results["errors_type"] = type(errors).__name__
if isinstance(errors, dict):
    results["errors_keys"] = list(errors.keys())[:20]
    results["errors_count"] = len(errors)
elif isinstance(errors, list):
    results["errors_count"] = len(errors)

# === 7. Cross-check against Strike 3 claims ===
strike3_claims = {
    "cells": 2548,
    "rows": 65536,
    "n_minus": 48,
    "c0": "3/50",
}
results["strike3_claims"] = strike3_claims

# Check cells count
cells_count = results.get("cells_count", 0)
results["cells_vs_strike3"] = {
    "claimed": 2548,
    "actual": cells_count,
    "match": cells_count == 2548,
}

# Check block_options for c0=3/50, n_-=48
bo_str = json.dumps(block_options)
results["block_options_contains_c0_3_50"] = "3/50" in bo_str
results["block_options_contains_w0_39_50"] = "39/50" in bo_str

# Find max dimensions in cells
max_row = 0
max_col = 0
if isinstance(cells, dict):
    for k, v in cells.items():
        if isinstance(v, dict):
            for dim_key in ("rows", "cols", "n", "m", "size", "dim"):
                if dim_key in v:
                    val = v[dim_key]
                    if isinstance(val, (int, float)):
                        max_row = max(max_row, int(val))
        elif isinstance(v, list) and len(v) > 0:
            max_row = max(max_row, len(v))
results["cells_max_dimension_observed"] = max_row

# === Output ===
out_path = f"{BASE}/hf_cert_sample/topology_analysis.json"
with open(out_path, "w") as f:
    json.dump(results, f, indent=2, default=str)

# Print summary
print("=" * 80)
print("HF CERT TOPOLOGY ANALYSIS — 24 MiB Range-Stream Prefix")
print("=" * 80)
print(f"\nSHA256SUMS total entries: {total_files}")
print(f"\nTop-level directories:")
for k, v in top_level.most_common(20):
    print(f"  {k}: {v}")
print(f"\nalpha1/ subdirectories:")
for k, v in alpha1_subdirs.most_common(30):
    print(f"  {k}: {v}")
print(f"\nFile extensions:")
for k, v in extensions.most_common(20):
    print(f"  .{k}: {v}")
print(f"\nSecond-level directories (top 30):")
for k, v in second_level.most_common(30):
    print(f"  {k}: {v}")
print(f"\nblock_options.json blocks: {len(block_options.get('blocks', []))}")
for b in block_options.get("blocks", []):
    print(f"  Block {b['first']}-{b['last']}: port_folders={b['port_folders']}, hold_folders={b['hold_folders']}")
    print(f"    Q={b['options'].get('Q')}, c={b['options'].get('c')}, w0={b['options'].get('w0')}, tau={b['options'].get('tau')}")
print(f"\ncells.json: type={results['cells_type']}, count={results.get('cells_count', 'N/A')}")
print(f"booking_rectangles.json keys: {results['booking_rectangles_keys']}")
print(f"booking_rectangles total entries: {results['booking_rectangles_total_entries']}")
print(f"elimination_order.json: type={results['elimination_order_type']}, count={results.get('elimination_order_count', 'N/A')}")
print(f"errors.json: type={results['errors_type']}, count={results.get('errors_count', 'N/A')}")
print(f"\n=== Strike 3 Cross-Check ===")
print(f"  cells: claimed=2548, actual={cells_count}, match={cells_count == 2548}")
print(f"  block_options contains '3/50': {'3/50' in bo_str}")
print(f"  block_options contains '39/50': {'39/50' in bo_str}")
print(f"\nFull results: {out_path}")
