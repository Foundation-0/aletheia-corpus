import json
import math
from fractions import Fraction
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "tubeguard_pr182_audit"
STUDY = SNAP / "siliquant" / "studies" / "wilkinson-tubeguard-unification"
R1A = json.loads((STUDY / "receipts" / "tubeguard_1a_siligoedel_receipt.json").read_text(encoding="utf-8"))
R1B = json.loads((STUDY / "receipts" / "tubeguard_1b_qwen4_moe_receipt.json").read_text(encoding="utf-8"))

print("=== NVML INTERNAL CONSISTENCY ===")
for name, r in [("R1A", R1A), ("R1B", R1B)]:
    nv = r["nvml_telemetry"]
    w = nv["nvml_avg_power_w"]
    t = nv["nvml_wall_seconds"]
    j = nv["energy_j_total"]
    wh = nv["energy_wh_run"]
    jpt = nv["energy_j_per_tok"]
    tpj = nv["energy_tok_per_j"]
    toks = nv["total_tokens_processed"]
    print(f"{name}: total_wall_seconds={r['total_wall_seconds']} nvml_wall_seconds={t}")
    print(f"  W*t = {w*t:.3f} vs energy_j_total = {j:.3f} (diff={abs(w*t-j):.3f})")
    print(f"  j/3600 = {j/3600:.6f} vs energy_wh_run = {wh:.6f} (diff={abs(j/3600-wh):.7f})")
    print(f"  j/toks = {j/toks:.7f} vs energy_j_per_tok = {jpt:.7f}")
    print(f"  toks/j = {toks/j:.5f} vs energy_tok_per_j = {tpj:.5f}")
    print(f"  jpt*tpj = {jpt*tpj:.7f}")

print("\n=== R1A: HOLM BONFERRONI ===")
print(json.dumps(R1A["holm_bonferroni_adjusted_pvalues"], indent=2))

print("\n=== R1A: TEST A1 PC-WSC ===")
a1 = R1A["test_a1_pcwsc"]
for k, v in a1.items():
    if k not in ("per_layer_stats", "layers", "layer_details", "per_layer"):
        if not (isinstance(v, list) and len(v) > 8):
            print(f"  {k}: {json.dumps(v)[:350]}")
        else:
            print(f"  {k}: list[{len(v)}]")
# Inspect layer 0 and layer 4 if present
for lk in ("per_layer_audit", "audited_layers", "layer_results", "per_layer_3bit_ldl", "layers_audited", "layer_stats"):
    if lk in a1:
        print(f"  FOUND {lk}: type={type(a1[lk]).__name__} len={len(a1[lk])}")
print("  a1 keys:", list(a1.keys()))
for k, v in a1.items():
    if isinstance(v, list) and v and isinstance(v[0], dict):
        print(f"  list {k}[0] keys={list(v[0].keys())}")
        for row in v:
            lid = row.get("layer", row.get("layer_idx"))
            if lid in (0, 4):
                print(f"    {k} layer={lid}: {json.dumps(row)[:500]}")

print("\n=== R1A: TEST A2 SILIGOEDEL V3.2 LIVE ===")
a2s = R1A["test_a2_siligoedel_v32_live"]
for k, v in a2s.items():
    if not (isinstance(v, (list, dict)) and len(json.dumps(v)) > 600):
        print(f"  {k}: {json.dumps(v)}")
    else:
        print(f"  {k}: {json.dumps(v)[:600]}...")

print("\n=== R1A: TEST A2 NVFP4 ARMS ===")
for arm, d in R1A["test_a2_nvfp4_arms"].items():
    print(f"  ARM {arm}:")
    for k, v in d.items():
        if k in ("quant_ppl", "ref_ppl", "flip_rate", "n_flips", "n_tokens", "margin_auroc", "margin_auroc_ci95",
                 "entropy_auroc", "tg_10pct_recall", "rand_10pct_recall_mean", "ent_10pct_recall",
                 "tg_minus_rand_10pct", "tg_minus_ent_10pct", "survival_64_base", "survival_64_tg10",
                 "survival_64_multiplier", "h5_false_safe", "tier1_head_only", "budgets", "false_safe_above_median"):
            print(f"    {k}: {json.dumps(v)[:350]}")
    print(f"    ALL KEYS: {list(d.keys())}")

print("\n=== R1A: TEST A3 NVFP4 ===")
a3 = R1A["test_a3_nvfp4"]
for k, v in a3.items():
    if len(json.dumps(v)) < 500:
        print(f"  {k}: {json.dumps(v)}")
    else:
        print(f"  {k}: keys/len={list(v.keys()) if isinstance(v, dict) else len(v)}")
        if isinstance(v, dict):
            for sk, sv in v.items():
                print(f"    {sk}: {json.dumps(sv)[:300]}")
        elif isinstance(v, list) and len(v) > 0:
            print(f"    [0]: {json.dumps(v[0])[:300]}")
            print(f"    [-1]: {json.dumps(v[-1])[:300]}")

print("\n=== R1B: ARCHITECTURE & HOLM ===")
print("arch:", json.dumps(R1B["architecture"], indent=2))
print("holm:", json.dumps(R1B["holm_bonferroni_adjusted_pvalues"], indent=2))
print("live_causal:", json.dumps(R1B["live_causal_router_tubeguard"], indent=2))

print("\n=== R1B: ARMS SUMMARY ===")
for arm, d in R1B["arms"].items():
    print(f"  ARM {arm}: keys={list(d.keys())}")
    for k, v in d.items():
        if len(json.dumps(v)) < 450:
            print(f"    {k}: {json.dumps(v)}")
        elif isinstance(v, dict):
            print(f"    {k}: dict keys={list(v.keys())[:10]}")
            for sk in ("pooled_ratio", "ratio_by_swaps", "strata_gt_1", "n_strata", "perm_p_value", "holm_p", "auroc", "ci95", "false_safe_rate", "false_safe_count", "n_flips", "wilson_ci95", "10pct", "0.10", "tg_10pct", "ent_10pct"):
                if sk in v:
                    print(f"      {sk}: {json.dumps(v[sk])[:250]}")
