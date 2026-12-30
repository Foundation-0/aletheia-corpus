import json
from pathlib import Path
D = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_a/why_peel_a")
p1 = json.loads((D/"part1_baselines.json").read_text())
p2 = json.loads((D/"part2_anatomy.json").read_text())
p3 = json.loads((D/"part3_multiseed.json").read_text())
print("=== REPRO max |dU| ===", max(v["abs_du"] for v in p1["reproduction"].values()))
for s in ("gsm","arc","web"):
    r = p1["studies"][s]
    print(f"\n-- {s} --")
    for k in ("a0_base_qwen","grad_only_a1","rsi_coord","uniform_search"):
        v=r[k]; print(f"{k:16s} C={v['C']} W={v['W']} pts={v['points']} U={v['U']:.6f} cov={v['coverage']:.4f} false={v['false_rate']:.4f} accE={v['acc_emitted']:.4f}")
    print("alpha grid U:", {k: round(v["U"],5) for k,v in r["alpha_grid"].items()})
    print("alpha* oracle:", r["alpha_star_oracle"]["param"], round(r["alpha_star_oracle"]["U"],6), "C/W", r["alpha_star_oracle"]["C"], r["alpha_star_oracle"]["W"])
    print("T* on grad:", r["temp_star_grad_oracle"]["param"], round(r["temp_star_grad_oracle"]["U"],6), r["temp_star_grad_oracle"]["C"], r["temp_star_grad_oracle"]["W"], "cov", round(r["temp_star_grad_oracle"]["coverage"],4))
    print("T* on base:", r["temp_star_base_oracle"]["param"], round(r["temp_star_base_oracle"]["U"],6), "T* on rsi:", r["temp_star_rsi_oracle"]["param"], round(r["temp_star_rsi_oracle"]["U"],6))
    print("T on grad curve:", {k: round(v["U"],4) for k,v in r["temp_on_grad_grid"].items() if float(k) in (0.7,1.0,1.3,1.5,1.6,1.8,2.0)})
print("\nPOOLED oracle:", json.dumps(p1["pooled_oracle"]))
# macros
def macro(key):
    return sum(p1["studies"][s][key]["U"] for s in ("gsm","arc","web"))/3
print("macro rsi", macro("rsi_coord"), "uniform", macro("uniform_search"), "grad", macro("grad_only_a1"), "a0", macro("a0_base_qwen"))
print("\n=== ANATOMY ===")
for a in p2["anatomy_gradB_A"]:
    print(f"k={a['k']} |B|={a['norm_B']:.3f} |A|={a['norm_A']:.3f} prod={a['prod_norm']:.3f} a_rsi={a['a_rsi']} a_uni={a['a_uniform']} |Ah| gsm/arc/web={[round(v,3) for v in a['mean_abs_Ah'].values()]}")
    print("  top+:", [(b[1], round(b[2],3)) for b in a["top_pos"][:5]], " top-:", [(b[1], round(b[2],3)) for b in a["top_neg"][:5]])
print("\n=== ARGMAX / THRESH / TEMP ===")
for s in ("gsm","arc","web"):
    for arm, v in p2["argmax_and_thresholds"][s].items():
        print(f"{s} {arm:16s} argmaxacc={v['argmax_acc']:.4f} pmaxmean={v['pmax_mean']:.3f} bestThr={v['best_thr_oracle']['thr']} U={v['best_thr_oracle']['U']:.5f} (C{v['best_thr_oracle']['C']}/W{v['best_thr_oracle']['W']}) U@T1.5={v['temp_at']['1.5']['U']:.5f} U@T1.6={v['temp_at']['1.6']['U']:.5f}")
print("\n=== BYTE CLASS rsi-uniform ===")
for s in ("gsm","arc","web"):
    print(s, {k:(v["n"], v["d_points_rsi_minus_uniform"], v["dC_rsi_uniform"], v["dW_rsi_uniform"]) for k,v in p2["byte_class_decomp"][s]["by_target_class"].items()})
    print(" transitions:", p2["byte_class_decomp"][s]["transitions"])
print("\n=== SWAP reverse (uniform->rsi) ===")
for s in ("gsm","arc","web"):
    print(s, [st.get("delta_points_vs_prev") for st in p2["swap_paths"][s]["uniform_to_rsi"][1:]], "fwd:", [st.get("delta_points_vs_prev") for st in p2["swap_paths"][s]["rsi_to_uniform"][1:]])
print("\n=== TRAJECTORY ===")
print(json.dumps(p3["trajectory"], indent=1))
print("\n=== MULTISEED summary ===")
for cal, summ in p3["multiseed_oracle"]["summary"].items():
    print(f"cal={cal}")
    for arm in ("rsi_coord","uniform_search"):
        v=summ[arm]; print(f" {arm:16s} calU mean={v['cal_U']['mean']:.5f} sd={v['cal_U']['sd']:.5f} | macro mean={v['macro_U_oracle']['mean']:.5f} sd={v['macro_U_oracle']['sd']:.5f} | transfer mean={v['transfer_U']['mean']:.5f} sd={v['transfer_U']['sd']:.5f} | acc={v['accepted_mean']}")
    for key in ("cal_U","macro_U_oracle","transfer_U"):
        v=summ[f"paired_rsi_minus_uniform_{key}"]; print(f" paired {key}: mean={v['mean']:.5f} sd={v['sd']:.5f} fracpos={v['frac_positive']} range=[{v['min']:.4f},{v['max']:.4f}]")
    for arm in ("rsi_coord","uniform_search"):
        print(f" {arm} a3 final counts:", summ[arm]["final_a_mode"]["3"], " a7:", summ[arm]["final_a_mode"]["7"], " a0:", summ[arm]["final_a_mode"]["0"], " a4:", summ[arm]["final_a_mode"]["4"])
