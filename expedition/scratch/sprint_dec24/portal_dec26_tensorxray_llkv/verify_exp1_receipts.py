#!/usr/bin/env python3
"""READ-ONLY independent verification of EXP-1 receipts.

Re-implements Spearman rho + the seeded permutation test from scratch and
compares against every receipt number. Computes permutation-null bounds,
top-cliff rankings, and the exact discrepancy caused by emulating
tensor-xray's 5-decimal rounding of BBP inputs on all 334 W4 matrices.
Writes nothing. Run:
  PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" \\
    $HOME/.venvs/aletheia-gpu/bin/python3 -I -B verify_exp1_receipts.py
(system python3 lacks numpy on this machine; the venv interpreter matches
the recorded EXP-1 environment: Python 3.12.16, numpy 2.5.5)
"""
import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy.stats import rankdata

PORTAL = Path(__file__).resolve().parent
PERM_SEED_TAG = "EXP1-BBP-CLIFF-20261226"
N_PERM = 2000

ft = json.loads((PORTAL / "exp1_feature_table.json").read_text())
res = json.loads((PORTAL / "exp1_bbp_cliff_results.json").read_text())
sup = json.loads((PORTAL / "exp1_bbp_supplement.json").read_text())
k95t = json.loads((PORTAL / "exp1_k95_table.json").read_text())
k95a = json.loads((PORTAL / "exp1_k95_analysis.json").read_text())

fails = []
def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg)
    if not cond:
        fails.append(msg)

def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()

# ---------------- independent statistics (fresh implementation) -------------
def pearson(a, b):
    a = np.asarray(a, dtype=np.float64); b = np.asarray(b, dtype=np.float64)
    ac = a - a.mean(); bc = b - b.mean()
    den = math.sqrt(float((ac * ac).sum()) * float((bc * bc).sum()))
    return 0.0 if den == 0.0 else float((ac * bc).sum()) / den

def spearman_perm_full(x, y, seed_tag):
    """Returns rho, p, and null-distribution bounds (max, p95 of |rho_null|)."""
    x = np.asarray(x, dtype=np.float64); y = np.asarray(y, dtype=np.float64)
    n = x.size
    rx = rankdata(x); ry = rankdata(y)
    rho = pearson(rx, ry)
    seed = int.from_bytes(
        hashlib.sha256(f"{PERM_SEED_TAG}|{seed_tag}".encode()).digest()[:8], "little")
    rng = np.random.default_rng(seed)
    rxc = rx - rx.mean(); ryc = ry - ry.mean()
    den = math.sqrt(float((rxc * rxc).sum()) * float((ryc * ryc).sum()))
    obs = abs(float((rxc * ryc).sum()) / den)
    null = np.empty(N_PERM)
    cnt = 0
    for i in range(N_PERM):
        rp = rng.permutation(ryc)
        r = abs(float((rxc * rp).sum()) / den)
        null[i] = r
        if r >= obs - 1e-12:
            cnt += 1
    p = (1.0 + cnt) / (1.0 + N_PERM)
    return {"rho": rho, "p": p, "n": int(n), "cnt": cnt,
            "null_max": float(null.max()), "null_p95": float(np.percentile(null, 95)),
            "obs_beats_null_frac": float((null < obs - 1e-12).mean())}

def down_keys(m):
    t = m["tensors"]
    return sorted((k for k, v in t.items() if v["group"] == "down_proj"),
                  key=lambda k: (t[k]["layer"], k))

def vec(m, keys, variant, feat):
    return [m["tensors"][k][variant][feat] for k in keys]

def tgt(m, keys, field):
    return [m["tensors"][k][field] for k in keys]

# ---------------- 1. receipt integrity ----------------------------------------
print("=== 1. receipt integrity ===")
check(sha256_file(PORTAL / "exp1_feature_table.json") == res["protocol"]["feature_table_sha256"],
      "feature_table sha256 matches protocol receipt")
payload = {k: v for k, v in res.items() if k not in ("generated_utc", "r4_verification")}
canon = hashlib.sha256(json.dumps(payload, sort_keys=True, allow_nan=False).encode()).hexdigest()
check(canon == "00091ca2ee2240959dac265fedb76655a15bd55b3cb5642950d7e792b137ed08",
      f"cliff_results canonical sha256 == log value (got {canon[:12]}...)")
check(sha256_file(PORTAL / "exp1_k95_table.json") == "14cdae14ca2095f12dc7280ff83a4245eca2ea3441451d364143d49d76ae3c28",
      "k95_table sha256 matches supplement log")

# ---------------- 2. within-down_proj Spearman vs tier1 LUT4 (main) -----------
print("\n=== 2. within-down_proj vs tier1 LUT4: independent rho/p vs receipts ===")
FEATS = ["s1_over_s2", "s1_over_bulk", "s1_over_bulk_tx", "pr", "pr_over_min_dim",
         "kurtosis", "max_over_rms", "col_max_over_rms_max", "col_max_over_rms_mean",
         "row_max_over_rms_max", "row_max_over_rms_mean", "top1_energy_frac"]
null_report = []
for name in ("spark_x26_4b", "nanbeige43_3b"):
    m = ft["models"][name]
    down = down_keys(m)
    y = tgt(m, down, "tier1_lut4_sqnr_db")
    for f in FEATS:
        x = vec(m, down, "raw", f)
        mine = spearman_perm_full(x, y, f"{name}|within_down|{f}|tier1")
        r = res["models"][name]["within_down_proj"][f]["vs_tier1_lut4"]
        ok = (mine["rho"] == r["rho"]) and (mine["p"] == r["p"]) and (mine["n"] == r["n"])
        check(ok, f"{name} {f}: rho={mine['rho']:+.6f} p={mine['p']:.6f} == receipt")
        null_report.append((name, f, mine))

print("\n--- permutation-null bounds (2000 shuffles; p floor = 1/2001 = 0.00049975) ---")
for name, f, mine in null_report:
    print(f"{name:15s} {f:22s} rho={mine['rho']:+.4f} p={mine['p']:.6f} "
          f"null_max|rho|={mine['null_max']:.4f} null_p95={mine['null_p95']:.4f} "
          f"obs_beats_null={mine['obs_beats_null_frac']*100:.1f}%")

# ---------------- 3. supplement: rounded vs unrounded BBP/PR ------------------
print("\n=== 3. supplement within_down_rounded: independent rho/p vs receipts ===")
RV = {"s1_over_s2": [("unrounded", None), ("round5", 5), ("round3", 3)],
      "s1_over_bulk": [("unrounded", None), ("round5", 5), ("round3", 3)],
      "pr": [("unrounded", None), ("round2", 2)]}
max_rho_shift = 0.0
for name in ("spark_x26_4b", "nanbeige43_3b"):
    m = ft["models"][name]
    down = down_keys(m)
    y = tgt(m, down, "tier1_lut4_sqnr_db")
    for f, variants in RV.items():
        base = vec(m, down, "raw", f)
        rho_un = None
        for vname, nd in variants:
            x = base if nd is None else [round(float(v), nd) for v in base]
            mine = spearman_perm_full(x, y, f"SUPP|{name}|wd|{f}|{vname}|tier1")
            r = sup["cache_stage"]["models"][name]["within_down_rounded"][f][vname]["vs_tier1_lut4"]
            ok = (mine["rho"] == r["rho"]) and (mine["p"] == r["p"])
            check(ok, f"{name} {f}/{vname}: rho={mine['rho']:+.6f} p={mine['p']:.6f} == receipt")
            if vname == "unrounded":
                rho_un = mine["rho"]
            else:
                max_rho_shift = max(max_rho_shift, abs(mine["rho"] - rho_un))
print(f"max |rho_rounded - rho_unrounded| across all rounded variants: {max_rho_shift:.3e}")

# ---------------- 4. k95 correlations -----------------------------------------
print("\n=== 4. k95 vs tier1 LUT4: independent rho/p vs receipts ===")
for name in ("spark_x26_4b", "nanbeige43_3b"):
    m = ft["models"][name]
    down = down_keys(m)
    allk = sorted(m["tensors"].keys())
    k95 = k95t["models"][name]["k95"]
    for scope, keys, tag in (("within_down_proj", down, "wd"), ("global_all_w4", allk, "global")):
        x = [k95[k]["k95"] for k in keys]
        y = tgt(m, keys, "tier1_lut4_sqnr_db")
        mine = spearman_perm_full(x, y, f"SUPP|{name}|k95|{tag}|tier1")
        r = k95a["models"][name][scope]["vs_tier1_lut4"]
        ok = (mine["rho"] == r["rho"]) and (mine["p"] == r["p"])
        check(ok, f"{name} k95 {scope}: rho={mine['rho']:+.6f} p={mine['p']:.6f} == receipt "
                  f"(null_max={mine['null_max']:.4f})")

# ---------------- 5. top-cliff rankings ----------------------------------------
print("\n=== 5. top-cliff rankings within down_proj (rank_desc, 1 = largest) ===")
CLIFF = {"spark_x26_4b": "model.layers.35.mlp.down_proj.weight",
         "nanbeige43_3b": "model.layers.21.mlp.down_proj.weight"}
RANK_FEATS = ["s1_over_s2", "s1_over_bulk", "s1_over_bulk_tx", "pr", "kurtosis",
              "max_over_rms", "col_max_over_rms_max", "row_max_over_rms_max"]
for name, ck in CLIFF.items():
    m = ft["models"][name]
    down = down_keys(m)
    ct = m["tensors"][ck]
    print(f"--- {name} {ck} (tier1={ct['tier1_lut4_sqnr_db']:.4f} dB, "
          f"tier2={ct['tier2_ih4_sqnr_db']:.4f} dB, gain={ct['sqnr_gain_db']:+.4f} dB) ---")
    for f in RANK_FEATS:
        vals = np.array([m["tensors"][k]["raw"][f] for k in down])
        v = ct["raw"][f]
        rank = int((vals > v).sum() + 1)
        receipt = sup["cache_stage"]["models"][name]["cliff_flag_test"]["tests"][f]["rank_desc"]
        check(rank == receipt, f"{name} {f}: value={v:.6g} rank_desc={rank}/{len(down)} == receipt")
    k95v = k95t["models"][name]["k95"][ck]["k95"]
    kvals = [k95t["models"][name]["k95"][k]["k95"] for k in down]
    krank = int((np.array(kvals) > k95v).sum() + 1)
    print(f"{name} k95: value={k95v} rank_desc={krank}/{len(down)} "
          f"(pop min/med/max={min(kvals)}/{float(np.median(kvals))}/{max(kvals)}) "
          f"[receipt cliff_k95={k95a['models'][name]['cliff_k95']}]")

# ---------------- 6. rounding discrepancy (honest numbers) --------------------
print("\n=== 6. tensor-xray 5-decimal rounding emulation on all 334 W4 matrices ===")
print("(emulation: round stored exact s1, s2, bulk stats to 5 decimals, then recompute ratios;")
print(" PR emulated at tensor-xray's round(pr, 2); spike thresholds s1/s2>=2.2, s1/bulk>=2.5, top1>=0.01)")
for name in ("spark_x26_4b", "nanbeige43_3b"):
    m = ft["models"][name]
    for scope, keys in (("down_proj", down_keys(m)), ("all_w4", sorted(m["tensors"].keys()))):
        stats = {f: {"n_diff": 0, "max_abs": 0.0, "max_rel": 0.0, "flips": 0}
                 for f in ("s1_over_s2", "s1_over_bulk", "s1_over_bulk_tx", "pr")}
        for k in keys:
            r = m["tensors"][k]["raw"]
            s1r, s2r = round(r["s1"], 5), round(r["s2"], 5)
            bmr = round(r["bulk_median_full"], 5)
            btr = round(r["bulk_edge_tx_s5_s8"], 5)
            exact = {"s1_over_s2": r["s1"] / r["s2"],
                     "s1_over_bulk": r["s1"] / r["bulk_median_full"],
                     "s1_over_bulk_tx": r["s1"] / r["bulk_edge_tx_s5_s8"],
                     "pr": r["pr"]}
            rounded = {"s1_over_s2": s1r / s2r if s2r > 0 else float("inf"),
                       "s1_over_bulk": s1r / bmr if bmr > 0 else float("inf"),
                       "s1_over_bulk_tx": s1r / btr if btr > 0 else float("inf"),
                       "pr": round(r["pr"], 2)}
            for f in stats:
                d = abs(exact[f] - rounded[f])
                rel = d / max(abs(exact[f]), 1e-300)
                if d > 0:
                    stats[f]["n_diff"] += 1
                    stats[f]["max_abs"] = max(stats[f]["max_abs"], d)
                    stats[f]["max_rel"] = max(stats[f]["max_rel"], rel)
            # spike-decision flips (tensor-xray thresholds on rounded inputs)
            top1r = round(r["top1_energy_frac"], 6)
            ex_spike = (r["top1_energy_frac"] >= 0.01) and (exact["s1_over_s2"] >= 2.2 or exact["s1_over_bulk"] >= 2.5)
            rd_spike = (top1r >= 0.01) and (rounded["s1_over_s2"] >= 2.2 or rounded["s1_over_bulk"] >= 2.5)
            if ex_spike != rd_spike:
                stats["s1_over_s2"]["flips"] += 1
        print(f"--- {name} [{scope}, n={len(keys)}] ---")
        for f, s in stats.items():
            print(f"  {f:16s} n_diff={s['n_diff']}/{len(keys)} max_abs_delta={s['max_abs']:.3e} "
                  f"max_rel_delta={s['max_rel']:.3e} spike_flips={s['flips']}")

# ---------------- 7. spectral rotation invariance ------------------------------
print("\n=== 7. spectral rotation invariance (raw vs rotated_h64) ===")
for name in ("spark_x26_4b", "nanbeige43_3b"):
    m = ft["models"][name]
    worst, worst_at = 0.0, None
    for k, v in m["tensors"].items():
        for f in ("s1_over_s2", "s1_over_bulk", "s1_over_bulk_tx", "pr", "top1_energy_frac"):
            a, b = v["raw"][f], v["rotated_h64"][f]
            d = abs(a - b) / max(abs(a), abs(b), 1e-300)
            if d > worst:
                worst, worst_at = d, f"{k}/{f}"
    r = sup["cache_stage"]["spectral_rotation_invariance"][name]
    check(abs(worst - r["max_rel_diff"]) < 1e-18 and worst_at == r["at"],
          f"{name}: max_rel_diff={worst:.3e} at {worst_at} == receipt")

print("\n" + ("ALL CHECKS PASSED" if not fails else f"{len(fails)} CHECK(S) FAILED"))
sys.exit(1 if fails else 0)
