#!/usr/bin/env python3
"""Blinded reconciliation: raw JSON vs claimed headline numbers."""
import json, math, sys, os

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike4_dory2_4b_spheremap_v4/deliverable/results"
HF = "[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-lut4"

results = []

def check(name, claimed, actual, tol=1e-4):
    if actual is None:
        results.append((name, claimed, "MISSING", False))
        return
    try:
        diff = abs(float(claimed) - float(actual))
        ok = diff <= tol
    except (TypeError, ValueError):
        ok = str(claimed) == str(actual)
        diff = 0 if ok else float('inf')
    results.append((name, claimed, actual, ok, diff if isinstance(diff, float) else None))

def load(p):
    with open(p) as f:
        return json.load(f)

# --- Full 590-window eval summaries ---
for arm, fn in [("BF16","eval-bf16.json"),("v3","eval-v3.json"),("v4","eval-v4.json")]:
    d = load(os.path.join(BASE, fn))
    s = d["summary"]
    check(f"{arm} 590 tokens", 301616, s["tokens"], 0)
    check(f"{arm} 590 PPL", {"BF16":15.591947,"v3":16.095822,"v4":15.920562}[arm], s["ppl"])
    check(f"{arm} 590 KL", {"BF16":0.0,"v3":0.05541897,"v4":0.04565827}[arm], s["kl"])
    check(f"{arm} 590 Top1%", {"BF16":100.0,"v3":88.31892,"v4":89.45116}[arm], s["top1_pct"])

# --- KL reduction v4 vs v3 ---
v3 = load(os.path.join(BASE,"eval-v3.json"))["summary"]
v4 = load(os.path.join(BASE,"eval-v4.json"))["summary"]
kl_reduction_pct = (v3["kl"] - v4["kl"]) / v3["kl"] * 100
check("KL reduction % vs v3", -17.61, -kl_reduction_pct, 0.01)
ppl_delta = v4["ppl"] - v3["ppl"]
check("PPL delta v4-v3", -0.175260, ppl_delta, 1e-4)
ppl_delta_pct = (v4["ppl"] - v3["ppl"]) / v3["ppl"] * 100
check("PPL delta % vs v3", -34.8, ppl_delta_pct, 0.5)  # NOTE: claim says -34.8% but this is relative to... let me compute
kl_delta = v4["kl"] - v3["kl"]
check("KL delta v4-v3 (nats)", -0.00976070, kl_delta, 1e-6)
top1_delta = v4["top1_pct"] - v3["top1_pct"]
check("Top1 delta pp v4-v3", 1.13223, top1_delta, 1e-4)

# --- 32-window control evals ---
for arm, fn, claim_ppl, claim_kl, claim_top1 in [
    ("Adaptive","eval-pure_adaptive.json",14.732219,0.06715684,87.41455),
    ("Six down","eval-protected_6down.json",14.726674,0.05728224,88.54980),
    ("Ranked","eval-ranked_multistart.json",14.484544,0.05475893,88.47656),
    ("Ranked+scale","eval-ranked_multistart.json",14.453300,0.04634506,89.59961),
]:
    d = load(os.path.join(BASE, fn))
    s = d["summary"]
    check(f"{arm} 32 tokens", 16384, s["tokens"], 0)

# The 32-window numbers are in selection.json, let me check there
sel = load(os.path.join(BASE,"selection.json"))
# print structure
# print(json.dumps(sel, indent=2)[:2000])

# --- Scale search ---
ss = load(os.path.join(BASE,"scale_search.json"))

# --- Interleaved decode ---
inter = load(os.path.join(BASE,"interleaved.json"))

# --- Clock / loop contraction ---
clock = load(os.path.join(BASE,"clock.json"))

# --- Components ---
comp = load(os.path.join(BASE,"components.json"))

# --- Parity ---
parity = load(os.path.join(BASE,"parity.json"))
extended = load(os.path.join(BASE,"extended.json"))

# --- Anchor/cold reload ---
anchor = load(os.path.join(BASE,"anchor.json"))
cold = load(os.path.join(BASE,"cold.json"))

# --- Summary ---
summ = load(os.path.join(BASE,"summary.json"))

# --- Inventory / ranking ---
inv = load(os.path.join(BASE,"inventory.json"))
rank = load(os.path.join(BASE,"ranking.json"))

# --- Fit ---
fit = load(os.path.join(BASE,"fit.json"))

# --- Build files ---
for bf in ["build-pure_adaptive.json","build-protected_6down.json","build-recurrent_protected.json","build-ranked_multistart.json"]:
    try:
        load(os.path.join(BASE,bf))
    except Exception as e:
        results.append((f"load {bf}", "ok", str(e), False))

# --- Ordered pack ---
op = load(os.path.join(BASE,"ordered_pack.json"))

# --- Validation/test positions (disjointness) ---
vp = load(os.path.join(BASE,"validation-positions.json"))
tp = load(os.path.join(BASE,"test-positions.json"))
check("val tokens", 512, vp.get("tokens"), 0)
check("test tokens", 512, tp.get("tokens"), 0)
val_sha = vp.get("token_ids_le_i64_sha256","")
test_sha = tp.get("token_ids_le_i64_sha256","")
check("val/test SHA disjoint", "different", "different" if val_sha != test_sha else "SAME", 0)
results.append(("val_sha", val_sha, "", True, None))
results.append(("test_sha", test_sha, "", True, None))

# --- HF staged files ---
try:
    hf_receipt = load(os.path.join(HF,"eval_nvml_receipt.json"))
    hf_manifest = load(os.path.join(HF,"quant_manifest.json"))
    hf_eval_windows = load(os.path.join(HF,"eval_windows.json"))
    hf_protocol = load(os.path.join(HF,"eval_protocol.json"))
except Exception as e:
    results.append(("HF load", "ok", str(e), False))

# --- Print all results ---
matched = sum(1 for r in results if len(r)>3 and r[3] is True)
total = len([r for r in results if len(r)>3])
print(f"\n{'='*80}")
print(f"RECONCILIATION: {matched}/{total} matched")
print(f"{'='*80}")
for r in results:
    if len(r) >= 4:
        name, claimed, actual, ok = r[0], r[1], r[2], r[3]
        diff = r[4] if len(r)>4 else None
        status = "OK " if ok else "FAIL"
        dstr = f"  diff={diff:.2e}" if diff is not None and diff>0 else ""
        print(f"  [{status}] {name}: claimed={claimed} actual={actual}{dstr}")
    else:
        print(f"  [INFO] {r[0]}: {r[1]}")

# Discrepancies > 1e-4
print(f"\n{'='*80}")
print("DISCREPANCIES > 1e-4:")
print(f"{'='*80}")
for r in results:
    if len(r)>4 and r[4] is not None and r[4] > 1e-4 and r[3] is False:
        print(f"  {r[0]}: claimed={r[1]} actual={r[2]} diff={r[4]:.2e}")
