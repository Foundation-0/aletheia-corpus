import json
from fractions import Fraction
from pathlib import Path

SNAP = Path.home() / ".cache" / "aletheia-snaps" / "tubeguard_pr182_audit"
STUDY = SNAP / "siliquant" / "studies" / "wilkinson-tubeguard-unification"
R1A = json.loads((STUDY / "receipts" / "tubeguard_1a_siligoedel_receipt.json").read_text(encoding="utf-8"))
R1B = json.loads((STUDY / "receipts" / "tubeguard_1b_qwen4_moe_receipt.json").read_text(encoding="utf-8"))

print("=== 1. R1A TEST A1 EXACT NUMBERS ===")
a1 = R1A["test_a1_pcwsc"]
for row in a1["per_layer_pcwsc_int3"]:
    if row["layer"] in (0, 4):
        print(f"Layer {row['layer']}:", json.dumps(row, indent=2))
# Check layer 0 improvement a_star vs 0.15
l0 = [r for r in a1["per_layer_pcwsc_int3"] if r["layer"] == 0][0]
h0_star = l0["a_star_exact"]["hessian_weighted_mse"]
h0_015 = l0["a_0.15"]["hessian_weighted_mse"]
print(f"L0 hMSE star={h0_star:.6e}, 0.15={h0_015:.6e}, rel={(h0_star-h0_015)/h0_015*100:.3f}%")
# Check layer 4 frob mse reduction star vs 0.01
l4 = [r for r in a1["per_layer_pcwsc_int3"] if r["layer"] == 4][0]
f4_star = l4["a_star_exact"]["frob_mse"]
f4_001 = l4["a_0.01"]["frob_mse"]
print(f"L4 frob star={f4_star:.6e}, 0.01={f4_001:.6e}, rel={(f4_star-f4_001)/f4_001*100:.3f}%")
# Check wins of a=0.01 across 16 layers
wins_001_vs_all = 0
for r in a1["per_layer_pcwsc_int3"]:
    h001 = r["a_0.01"]["hessian_weighted_mse"]
    others = [r[k]["hessian_weighted_mse"] for k in ("a_0.00", "a_0.15", "a_star_exact")]
    if all(h001 <= o for o in others):
        wins_001_vs_all += 1
print(f"a=0.01 <= all other policies on {wins_001_vs_all}/{len(a1['per_layer_pcwsc_int3'])} layers")
# Check strict beats
strict_001 = sum(1 for r in a1["per_layer_pcwsc_int3"] if r["a_0.01"]["hessian_weighted_mse"] < min(r["a_0.15"]["hessian_weighted_mse"], r["a_star_exact"]["hessian_weighted_mse"]))
print(f"a=0.01 strictly beats 0.15 & a_star on {strict_001}/16 layers")
# Check mean of 16 layers
for k in ("a_0.00", "a_0.01", "a_0.15", "a_star_exact"):
    m = sum(r[k]["hessian_weighted_mse"] for r in a1["per_layer_pcwsc_int3"]) / 16
    print(f"  recomputed mean_hmse[{k}] = {m:.12e} vs receipt {a1['mean_hmse'][k]:.12e}")

print("\n=== 2. R1A TEST A2 EXACT NUMBERS ===")
for name, d in [("live_v32", R1A["test_a2_siligoedel_v32_live"])] + list(R1A["test_a2_nvfp4_arms"].items()):
    print(f"\n[{name}] ppl={d['quant_ppl']} ref={d['ref_ppl']} flips={d['n_flips']}/{d['n_tokens']} ({d['flip_rate']*100:.2f}%)")
    print("  margin_auroc:", d["auroc_inference_observable_margin"])
    print("  entropy_auroc:", d["auroc_inference_observable_entropy"]["auroc"])
    for b in ("1pct", "5pct", "10pct", "20pct"):
        if b in d["budgets"]:
            bd = d["budgets"][b]
            tg_key = "tubeguard_margin" if "tubeguard_margin" in bd else ("tubeguard" if "tubeguard" in bd else [k for k in bd if "tg" in k or "margin" in k or "tubeguard" in k][0])
            print(f"  budget {b} (keys={list(bd.keys())}): tg={bd[tg_key]['flip_recall']*100:.2f}% "
                  f"rand={bd['null_random_5seed']['flip_recall_mean']*100:.2f}% "
                  f"ent={bd['null_entropy']['flip_recall']*100:.2f}% "
                  f"tg-rand={bd['delta_tg_minus_random_pp']:.3f}pp (p={bd['mcnemar_tg_vs_random_p']:.3e}) "
                  f"tg-ent={bd['delta_tg_minus_entropy_pp']:.3f}pp (p={bd['mcnemar_tg_vs_entropy_p']:.3e}) "
                  f"tg_dict={json.dumps(bd[tg_key])}")
    print("  h5_false_safe:", d["h5_false_safe_blindspot"])
    print("  survival:", d["autoregressive_survival"])

print("\n=== 3. R1A TEST A3 EXACT NUMBERS ===")
a3 = R1A["test_a3_nvfp4"]
tot_blocks = sum(x["n_blocks"] for x in a3["abs_mu_decile_stratification"])
print(f"Total blocks across 10 deciles = {tot_blocks:,} (mean per decile = {tot_blocks/10:,.1f})")
m_naive = a3["weight_mse_mean"]["naive"]
m_unc = a3["weight_mse_mean"]["fwht_uncentered"]
m_mc = a3["weight_mse_mean"]["fwht_meancentered"]
print(f"MSE naive={m_naive}, unc={m_unc} ({(m_unc-m_naive)/m_naive*100:+.2f}%), mc={m_mc} ({(m_mc-m_naive)/m_naive*100:+.2f}%)")
d9 = a3["abs_mu_decile_stratification"][-1]
print(f"Decile 9: mc vs unc = {(d9['mse_fwht_meancentered']-d9['mse_fwht_uncentered'])/d9['mse_fwht_uncentered']*100:.2f}%, "
      f"mc vs naive = {(d9['mse_fwht_meancentered']-d9['mse_naive'])/d9['mse_naive']*100:.2f}%")

print("\n=== 4. R1B ARMS EXACT NUMBERS ===")
for arm, d in R1B["arms"].items():
    l2 = d["activation_l2_jump_shock"]
    oh = d["output_head_metrics"]
    strata = l2["strata_3buckets_x_3norm_terciles"]
    n_gt1 = sum(1 for s in strata if s["jump_ratio_median"] > 1.0)
    swaps = l2["graded_by_swapped_experts"]
    print(f"\n[{arm}] flip={d['router_any_flip_rate']*100:.2f}% (GDN={d['gdn_mean_any_flip_rate']*100:.2f}%, QSA={d['qsa_mean_any_flip_rate']*100:.2f}%) "
          f"jacc={d['router_mean_jaccard']:.4f} repl={d['router_mean_replacement_rate']:.6f}")
    print(f"  router_auroc={d['auroc_inference_observable_router_margin']['auroc']:.4f} "
          f"[{d['auroc_inference_observable_router_margin']['ci95_low']:.3f}, {d['auroc_inference_observable_router_margin']['ci95_high']:.3f}] "
          f"vs ent={d['auroc_inference_observable_router_entropy']['auroc']:.4f}")
    print(f"  L2 pooled={l2['pooled_jump_ratio_median']:.4f}x strata>1={n_gt1}/{len(strata)} perm_p={l2['stratified_perm_2000_p']:.6f}")
    print(f"  swaps={json.dumps(swaps)}")
    print(f"  out: ppl={oh['quant_ppl']} (ref={oh['ref_ppl']}) match={oh['output_argmax_match']*100:.2f}% flip={oh['output_flip_rate']*100:.2f}% "
          f"out_auroc={oh['auroc_output_margin']['auroc']:.4f} tg10={oh['output_tg10_flip_recall']*100:.2f}% ent10={oh['output_ent10_flip_recall']*100:.2f}% "
          f"h5={oh['h5_false_safe_frac_of_flips']*100:.2f}% ci={oh['h5_false_safe_ci95']}")

print("\n=== 5. R1B UPSTREAM DRIFT SHARE (router_fp16 / all) ===")
for base in ("nvfp4_naive", "nvfp4_mcfwht", "int4_g64", "int3_g64"):
    a_all = R1B["arms"][f"{base}_all"]
    a_fp16 = R1B["arms"][f"{base}_router_fp16"]
    r_flip = a_fp16["router_any_flip_rate"] / a_all["router_any_flip_rate"] * 100
    r_repl = a_fp16["router_mean_replacement_rate"] / a_all["router_mean_replacement_rate"] * 100
    diff_pp = (a_all["router_any_flip_rate"] - a_fp16["router_any_flip_rate"]) * 100
    ppl_diff = a_all["output_head_metrics"]["quant_ppl"] - a_fp16["output_head_metrics"]["quant_ppl"]
    print(f"  {base:14s}: flip_all={a_all['router_any_flip_rate']*100:.2f}% fp16={a_fp16['router_any_flip_rate']*100:.2f}% "
          f"drop={diff_pp:.2f}pp  fp16/all(flip)={r_flip:.2f}%  fp16/all(repl)={r_repl:.2f}%  ppl_drop={ppl_diff:+.4f}")

# Check 92.0% PPL loss reduction
ppl_ref = R1B["arms"]["nvfp4_naive_all"]["output_head_metrics"]["ref_ppl"]
ppl_naive = R1B["arms"]["nvfp4_naive_all"]["output_head_metrics"]["quant_ppl"]
ppl_mc = R1B["arms"]["nvfp4_mcfwht_all"]["output_head_metrics"]["quant_ppl"]
print(f"\nPPL reduction: ({ppl_naive}-{ppl_mc})/({ppl_naive}-{ppl_ref}) = {(ppl_naive-ppl_mc)/(ppl_naive-ppl_ref)*100:.3f}%")
nll_ref = R1B["arms"]["nvfp4_naive_all"]["output_head_metrics"]["ref_nll"]
nll_naive = R1B["arms"]["nvfp4_naive_all"]["output_head_metrics"]["quant_nll"]
nll_mc = R1B["arms"]["nvfp4_mcfwht_all"]["output_head_metrics"]["quant_nll"]
print(f"NLL reduction: ({nll_naive}-{nll_mc})/({nll_naive}-{nll_ref}) = {(nll_naive-nll_mc)/(nll_naive-nll_ref)*100:.3f}%")

# Check Holm-Bonferroni recomputation on R1A and R1B!
print("\n=== 6. INDEPENDENT HOLM-BONFERRONI RECOMPUTATION ===")
def holm_adjust(pdict):
    items = sorted(pdict.items(), key=lambda kv: kv[1])
    m = len(items)
    adj = {}
    prev = 0.0
    for i, (k, p) in enumerate(items):
        val = min(1.0, max(prev, p * (m - i)))
        prev = val
        adj[k] = val
    return adj

r1a_raw = {
    "a1_star_vs_015": R1A["test_a1_pcwsc"]["paired_perm_p_star_vs_015"],
    "a1_star_vs_perm": R1A["test_a1_pcwsc"]["paired_perm_p_star_vs_perm"],
    "a2_siligoedel_tg10_vs_rand10": R1A["test_a2_siligoedel_v32_live"]["budgets"]["10pct"]["mcnemar_tg_vs_random_p"],
    "a2_siligoedel_tg10_vs_ent10": R1A["test_a2_siligoedel_v32_live"]["budgets"]["10pct"]["mcnemar_tg_vs_entropy_p"],
    "a2_nvfp4_naive_tg10_vs_rand10": R1A["test_a2_nvfp4_arms"]["nvfp4_naive"]["budgets"]["10pct"]["mcnemar_tg_vs_random_p"],
    "a2_nvfp4_mc_tg10_vs_rand10": R1A["test_a2_nvfp4_arms"]["nvfp4_fwht_meancentered"]["budgets"]["10pct"]["mcnemar_tg_vs_random_p"],
}
print("R1A Holm recomputed vs receipt:")
for k, v in holm_adjust(r1a_raw).items():
    rv = R1A["holm_bonferroni_adjusted_pvalues"][k]
    print(f"  {k:34s}: raw={r1a_raw[k]:.4e} rec={v:.6e} receipt={rv:.6e} match={abs(v-rv)<1e-12}")

r1b_raw = {
    "nvfp4_naive_strat_l2_jump": R1B["arms"]["nvfp4_naive_all"]["activation_l2_jump_shock"]["stratified_perm_2000_p"],
    "nvfp4_mcfwht_strat_l2_jump": R1B["arms"]["nvfp4_mcfwht_all"]["activation_l2_jump_shock"]["stratified_perm_2000_p"],
    "int4_strat_l2_jump": R1B["arms"]["int4_g64_all"]["activation_l2_jump_shock"]["stratified_perm_2000_p"],
    "int3_strat_l2_jump": R1B["arms"]["int3_g64_all"]["activation_l2_jump_shock"]["stratified_perm_2000_p"],
    "nvfp4_naive_rtg5_vs_rand5": R1B["arms"]["nvfp4_naive_all"]["router_tubeguard_offline_budgets"]["5pct"]["mcnemar_tg_vs_random_p"],
    "int3_rtg5_vs_rand5": R1B["arms"]["int3_g64_all"]["router_tubeguard_offline_budgets"]["5pct"]["mcnemar_tg_vs_random_p"],
}
print("R1B Holm recomputed vs receipt:")
for k, v in holm_adjust(r1b_raw).items():
    rv = R1B["holm_bonferroni_adjusted_pvalues"][k]
    print(f"  {k:34s}: raw={r1b_raw[k]:.4e} rec={v:.6e} receipt={rv:.6e} match={abs(v-rv)<1e-12}")
