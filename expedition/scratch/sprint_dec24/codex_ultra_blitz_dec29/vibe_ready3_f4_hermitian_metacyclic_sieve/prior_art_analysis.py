#!/usr/bin/env python3
"""Comprehensive prior-art analysis: check all 112 improved cells + 6 strict wins
against PR#35's MinT and SambaleExtra bounds data.

For each of our cells (n,k) with pinned [lo,hi] and our new_hi:
  - Convert to k-bound perspective: our claim is k_4(n, new_hi+1) <= k-1
    (i.e., no [n,k,new_hi+1]_4 code exists)
  - Check if MinT or SambaleExtra already prove k_4(n, d) <= k-1 for d = new_hi+1
    (which would mean our exclusion is already known)
  - Also check if MinT/Sambale prove even tighter bounds (d > new_hi+1)
"""
import csv
import json
import subprocess
import base64

HERE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve"

# Load PR#35 bounds.csv (already fetched to /tmp/pr35_bounds.csv)
# Format: q,n,d,upper,source  where upper = upper bound on k for given (n,d)
pr35_bounds = {}  # (n,d) -> list of (upper_k, source)
with open("/tmp/pr35_bounds.csv") as f:
    for row in list(csv.reader(f))[1:]:
        if len(row) >= 5 and row[0] == "4":
            n, d, upper = int(row[1]), int(row[2]), int(row[3])
            source = row[4]
            key = (n, d)
            if key not in pr35_bounds:
                pr35_bounds[key] = []
            pr35_bounds[key].append((upper, source))

# Load our hits
with open(f"{HERE}/f4_hermitian_full_hits.json") as f:
    H = json.load(f)

# Load pinned table
pinned = {}
with open(f"{HERE}/pinned_gf4_grassl.csv") as f:
    for row in list(csv.reader(f))[1:]:
        pinned[(int(row[0]), int(row[1]))] = (int(row[2]), int(row[3]))

print("=== COMPREHENSIVE PRIOR-ART ANALYSIS ===")
print(f"PR#35 bounds.csv entries (q=4): {len(pr35_bounds)}")
print(f"Our improved cells: {len(H['hits'])}")
print()

# For each improved cell, check prior art
results = {
    "strict_wins": [],
    "all_cells": [],
    "summary": {},
}

for cell in H["hits"]:
    n, k = cell["n"], cell["k"]
    lo, hi = cell["lo"], cell["hi"]
    new_hi = cell["new_hi"]

    # Our claim: for each excluded d in [new_hi+1, hi], no [n,k,d]_4 exists
    # In k-bound terms: k_4(n, d) <= k-1 for each excluded d
    excluded_ds = [e["d"] for e in cell["exclusions"]]

    cell_prior_art = []
    for d in excluded_ds:
        key = (n, d)
        if key in pr35_bounds:
            for upper_k, source in pr35_bounds[key]:
                if upper_k <= k - 1:
                    cell_prior_art.append({
                        "d": d, "source": source, "prior_k_upper": upper_k,
                        "our_k": k, "already_excluded": True,
                    })

    # Also check: does prior art prove even tighter d_UB than our new_hi?
    # I.e., is there a d' > new_hi+1 where k_4(n,d') <= k-1 already known?
    tighter = []
    for d in range(new_hi + 2, hi + 1):
        key = (n, d)
        if key in pr35_bounds:
            for upper_k, source in pr35_bounds[key]:
                if upper_k <= k - 1:
                    tighter.append({"d": d, "source": source, "prior_k_upper": upper_k})

    entry = {
        "n": n, "k": k, "lo": lo, "hi": hi, "new_hi": new_hi,
        "excluded_ds": excluded_ds,
        "prior_art_already_excludes": cell_prior_art,
        "prior_art_tighter": tighter,
    }

    # Check if any strict win
    is_strict = any(e.get("class") == "STRICT_HERMITIAN_WIN" for e in cell["exclusions"])
    if is_strict:
        strict_info = []
        for e in cell["exclusions"]:
            if e.get("class") == "STRICT_HERMITIAN_WIN":
                strict_info.append({
                    "d": e["d"], "mode": e["mode"],
                    "unconditional_m1": e.get("unconditional_m1", False),
                })
        entry["strict_wins"] = strict_info
        results["strict_wins"].append(entry)

    results["all_cells"].append(entry)

# Print strict wins analysis
print("=== STRICT WINS: PRIOR ART CHECK ===")
for sw in results["strict_wins"]:
    n, k = sw["n"], sw["k"]
    print(f"\n[{n},{k}]_4: pinned [{sw['lo']},{sw['hi']}] -> new_hi={sw['new_hi']}")
    for s in sw.get("strict_wins", []):
        print(f"  Strict win at d={s['d']}: mode={s['mode']}, uncond_m1={s['unconditional_m1']}")
    if sw["prior_art_already_excludes"]:
        for pa in sw["prior_art_already_excludes"]:
            print(f"  *** ALREADY KNOWN: {pa['source']} proves k_4({n},{pa['d']}) <= {pa['prior_k_upper']} (we claim <= {k-1})")
    else:
        print(f"  NO prior art found in PR#35 bounds.csv for excluded d values")
    if sw["prior_art_tighter"]:
        for pt in sw["prior_art_tighter"]:
            print(f"  *** PRIOR ART TIGHTER: {pt['source']} proves k_4({n},{pt['d']}) <= {pt['prior_k_upper']}")

# Summary of all cells
already_known_count = sum(1 for c in results["all_cells"] if c["prior_art_already_excludes"])
tighter_count = sum(1 for c in results["all_cells"] if c["prior_art_tighter"])
print(f"\n=== SUMMARY (all {len(results['all_cells'])} improved cells) ===")
print(f"  Cells where prior art already excludes some d: {already_known_count}")
print(f"  Cells where prior art is even tighter: {tighter_count}")

# Save results
with open(f"{HERE}/prior_art_analysis.json", "w") as f:
    json.dump(results, f, indent=2, sort_keys=True)
print(f"\nSaved to {HERE}/prior_art_analysis.json")
