"""Render tables directly from replayed measurements."""
from meter import aggregate

NOTICE="Uncontrolled laptop GPU board-only telemetry (excluding CPU, RAM, and display); power and energy readings depend on thermal state, ambient temperature, fan curve, and dynamic power limits."

def table(header,rows):
    data=[header,["---"]*len(header),*rows]
    if any(len(row)!=len(header) for row in data):
        raise ValueError("table width")
    return "\n".join("| "+" | ".join(map(str,row))+" |" for row in data)

def results_page(summary):
    lens,pilot,depth=[summary[k] for k in ("lens","pilot","depth")]
    best=lens["selected"]
    parts=["# Where the corrections transferred",
           table(["Test","Decision"],[["Final state",lens["verdict"]],["Attention cache",pilot["verdict"]],["Stopping rule",depth["verdict"]]]),
           "## Final state of Dory-2.0-4B",
           f"Calibration chose `{best}`. The first 32 directions accounted for {100*lens['ranks'][4][2]:.4f}% of the squared error. The effective rank was {lens['effective_rank']:.6f} using singular values and {lens['energy_rank']:.6f} using their squares. The mean error alone accounted for {100*lens['dark_fraction']:.6f}%.",
           table(["Rank","Singular value","Cumulative energy (%)"],[[r,f"{v:.9f}",f"{100*c:.8f}"] for r,v,c in lens["ranks"]]),
           "The complete [spectrum](results/lens.json) has 2,048 entries. The energy fractions measure the size of the error. They do not say how much a linear map of the compressed state can predict.",
           "The tables give divergence from the reference (KL), perplexity before and after fitting temperature, and first choice agreement. The [protocol](README.md) gives the data sources and decision rules."]
    delta=[]
    for split,label in (("eval_in","Encyclopaedia"),("eval_ood","Math")):
        q=lens["quality"][split]
        parts.extend(["### "+label,table(["Arm","KL","Raw PPL","Fitted PPL","Agreement (%)"],
            [[k,f"{r['kl']:.9f}",f"{r['ppl']:.7f}",f"{r['fitted_ppl']:.7f}",f"{r['top1']:.6f}"] for k,r in q.items()])])
        p=q[best]
        delta.append([label,f"{p['reduction']:+.6f}",*[f"{p[k]:+.10f}" for k in ("delta_kl","delta_label","delta_nll")]])
    parts.extend(["### Change per target",
        "Each change subtracts the raw baseline from the selected fit. The two log score terms sum to the change in negative log likelihood (NLL) in nats. A negative reduction means higher divergence.",
        table(["Set","KL reduction (%)","ΔKL","ΔLabel","ΔNLL"],delta),
        "The in-domain improvement in the observed log score came mostly from the label term. On math questions both terms increased. First choice agreement fell beyond the allowance on both sets.",
        "### Single request decode",
        table(["Arm","Tokens/s","Tokens/J","Latency change (%)"],
              [[k,f"{r['tps']:.5f}",f"{r['tpj']:.6f}",f"{100*(r['latency']-1):+.5f}"] for k,r in lens["timing"].items()]),
        "## Last attention cache of Qwen2.5-0.5B",
        "A rounds values symmetrically. B3 and B4 clip keys and values at fixed channel limits and round to three and four bits. Transfer compares squared errors of mean suffix vectors with raw rounding. Point compares individual cache entries. Lower ratios mean smaller errors."])
    for tag,r in pilot["regimes"].items():
        arms=r["arms"]
        p=arms["prefix_pilot"]
        base=arms["raw"]["quality"]["both"]
        q=p["quality"]["both"]
        parts.extend([f"### {tag} ({r['verdict']})",
            f"The pilot changed KL by {100*(q['kl']/base['kl']-1):+.5f}% and raw PPL by {q['ppl']-base['ppl']:+.7f} against raw rounding. Its transfer ratio against the static offset was {p['vs_dark'][0]:.6f}.",
            table(["Arm","KL","Raw PPL","Fitted PPL","Transfer","Head 0","Head 1","Point"],
                  [[k,*[f"{m['quality']['both'][field]:.9f}" for field in ("kl","ppl","fitted_ppl")],*[f"{v:.6f}" for v in m["transfer"]],f"{m['point'][0]:.6f}"] for k,m in arms.items()]),
            table(["Arm","Tokens/s","Tokens/J","Latency change (%)"],
                  [[k,f"{v['tps']:.5f}",f"{v['tpj']:.5f}",f"{100*(v['latency']-1):+.5f}"] for k,v in arms.items()])])
        missed=[k for k,v in r["gates"].items() if not v]
        if missed:
            parts.append("Failed comparisons include "+", ".join(k.replace("_"," ") for k in missed)+".")
    parts.extend(["### Isolating a head",
        "Each column below changes one head alone. The transfer columns above use the residual for that head. The text scores here measure the resulting change to the whole prediction.",
        table(["Grid","Arm","KL 0","Raw PPL 0","Fitted 0","KL 1","Raw PPL 1","Fitted 1"],
              [[tag,name,*[f"{m['quality'][h][field]:.8f}" for h in ("0","1") for field in ("kl","ppl","fitted_ppl")]] for tag,r in pilot["regimes"].items() for name,m in r["arms"].items()]),
        "## Stopping after two passes",
        "Every hard query had a zero second update. A small change could therefore indicate that the answer had yet to reach the query. The stress set fixes the hard distance at four. The standard set already has the same zero update on its three-hop and four-hop cases.",
        "Accuracy and hard accuracy are percentages. Exits count answers after two passes out of 2,048. Speed and efficiency divide the arm's rates by the fixed four-pass reader's rates within each round. The units are answers per second and answers per joule."])
    for key,r in depth["runs"].items():
        parts.extend([f"### Seed {key[:2]}, {key[2:]} ({r['hard']} hard queries)",
            table(["Arm","Accuracy","Hard","Exits","Answers/s","Answers/J","Speed","Efficiency"],
              [[k,f"{100*v['acc']:.5f}",f"{100*v['hard']:.5f}",v["exits"],f"{v['tps']:.3f}",f"{v['tpj']:.5f}",f"{v['speed']:.5f}",f"{v['efficiency']:.5f}"] for k,v in r["arms"].items()])])
    parts.extend(["The norm rule and margin rule also separated hard from easy queries. The risk fit paid to compute more features and failed to improve the margin rule's accuracy and speed together.",
        "## Timing and energy",NOTICE,
        "Each row pools the timed windows and their warmups. Samples include bracketing readings. Board peaks cover the whole monitored stage. A unit of work is a generated token for the text tests and an answer for the pointer test.",
        table(["Stage","Windows","Warmups","Samples","Min Hz","Max Hz","Max gap (ms)","Peak MiB","Mean W","J/unit","Units/J","Wh"],
            [[name,r["windows"],r["warmups"],r["sample_count"],*[f"{r[k]:.6f}" for k in ("min_hz","max_hz","max_gap_ms","board_mib","nvml_avg_power_w","energy_j_per_tok","energy_tok_per_j","energy_wh_run")]] for name,r in summary["telemetry"].items()]),
        "The [replay summary](results/summary.json) contains the individual decisions. The [final state](results/lens.nvml.json), [cache](results/pilot.nvml.json) and [pointer](results/depth.nvml.json) records give the timestamps, counts, energy and sampling checks for each window."])
    return "\n\n".join(parts)+"\n"
