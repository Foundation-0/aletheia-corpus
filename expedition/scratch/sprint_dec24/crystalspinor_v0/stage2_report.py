"""Deterministic reduction of the supervised Stage-2 measurements. No CUDA."""
from pathlib import Path
import json
import statistics
import math
from collections import defaultdict

HERE = Path(__file__).resolve().parent
VERDICT = HERE/"STAGE2_VERDICT.json"
REPORT = HERE/"CRYSTALSPINOR_V0_STAGE2_REPORT.md"
RECEIPT = HERE.parent/"CRYSTALSPINOR_V0_STAGE2_RECEIPT.md"
MODES = ("q115_nearest","q115_truncate","feedback","row_pow2","w8a8")
ENERGY = ("nvml_avg_power_w","energy_j_per_tok","energy_tok_per_j","energy_wh_run")


def stats(values):
    return dict(mean=statistics.mean(values),std=statistics.stdev(values))


def summarize(row):
    def metrics(v):
        t1,t2,t3 = [v[k] for k in ("T1","T2","T3")]
        a,b = (t1[k]["4"]["bpb"] for k in ("256","1024"))
        return dict(bpb_1x=a,bpb_4x=b,drift=b-a,
                    **{k:x["4"]["accuracy"] for k,x in t2.items()},
                    **{f"{k}_{depth}":x["accuracy"] for k,sub in t3.items() for depth,x in sub.items()})
    fp = row["eval"]["fp32"]
    base = metrics(fp)
    base["recall_minus_perm"] = base["recall_1"] - base["permutation"]
    base["recall_minus_decoy"] = base["recall_1"] - base["decoy_1"]
    row["metrics"] = dict(**base,lambda_L=statistics.mean(row["lambda_L"].values()),
        kick_recovery_pct=statistics.mean(row["kick_recovery_pct"].values()),
        **{k:row[k] for k in ("updates","tokens_per_s","peak_vram_mib",*ENERGY)})
    norms = row["gradient_norms"]
    row["gradient_summary"] = dict(maximum=max(norms), median=statistics.median(norms),
                                  clipped=sum(norm > 1. for norm in norms),
                                  clipped_fraction=sum(norm > 1. for norm in norms)/len(norms))
    row["degradation"] = {}
    sites = defaultdict(lambda:dict(values=0,saturation=0,nonfinite=0))
    for mode,v in row["eval"].items():
        for name,site in v["audit"].items():
            if not isinstance(site,dict) or "saturation" not in site:
                continue
            group = ("linear" if name.startswith("linear_") else "sphere" if name.startswith("sphere_") else name)
            for key in sites[group]:
                sites[group][key] += site[key]
        if mode=="fp32":
            continue
        scored = metrics(v)
        db = max(v["T1"][k]["4"]["bpb"]-x["4"]["bpb"] for k,x in fp["T1"].items())
        loss = max(x["accuracy"]-v[task][k][d]["accuracy"]
                   for task in ("T2","T3") for k,sub in fp[task].items() if k in v[task]
                   if k not in ("decoy_1","permutation") for d,x in sub.items() if d!="1")
        row["degradation"][mode] = dict(max_bpb_loss=db,max_accuracy_loss=loss,
            **{key:scored[key]-base[key] for key in scored})
    row["stability"] = {mode:{f"{task}_{k}_minus_4":m[f"{task}_{k}"]-m[f"{task}_4"]
                              for task in ("id","ood") for k in (8,12)}
                        for mode,v in row["eval"].items() for m in [metrics(v)]}
    row["stores"] = dict(sites)
    row["saturations"] = sum(x["saturation"] for x in sites.values())
    row["nonfinite"] = row["train_nonfinite"]+sum(x["nonfinite"] for x in sites.values())+sum(
        v["workspace_nonfinite"] for v in row["eval"].values())


def reduce_rows(data):
    runs = data["runs"]
    seeds = data["seeds"]
    arms = data["arms"]
    lookup = {(r["seed"],r["arm"]):r for r in runs}
    if len(runs)!=15 or len(lookup)!=15 or not data.get("worker_complete"):
        raise RuntimeError("Campaign incomplete")
    validate(data)
    data["protocol"] = dict(precision_n=256, fp32_t2_n=256, t3_n=256, calibration_n=16,
        kick_n=256, train_query_count=8, train_math_count=8, t1_eval_bytes=8192,
        train_window_cap_s=75, wall_target_s=1100, guard_timeout_s=1350,
        storage=dict(sphere="Q2.14",pcs="R=1-2^-14 Q1.15",ewald="Q4.11 or dyadic Q1.15"),
        precision_cases="T1 all, T2 single plus L1 four/eight, T3 ID/OOD all depths. Prefix controls FP32.",
        convergence_established=False)
    data["total_updates"] = sum(r["updates"] for r in runs)
    data["train_wh"] = sum(r["energy_wh_run"] for r in runs)
    data["campaign_wh"] = data["telemetry"]["joules"]/3600
    for row in runs:
        summarize(row)
    data["summary"] = {}
    for arm in arms:
        rows = [lookup[s,arm] for s in seeds]
        data["summary"][arm] = {key:stats([r["metrics"][key] for r in rows]) for key in rows[0]["metrics"]}
        for mode in rows[0]["degradation"]:
            data["summary"][arm][mode] = {key:stats([r["degradation"][mode][key] for r in rows])
                                            for key in rows[0]["degradation"][mode]}
    sites = {}
    for key in sorted({k for r in runs for k in r["stores"]}):
        sites[key] = {name:sum(r["stores"].get(key,{}).get(name,0) for r in runs)
                      for name in ("saturation","values","nonfinite")}
    data["stores"] = sites
    data["total_stores"] = {k:sum(x[k] for x in sites.values()) for k in ("saturation","nonfinite","values")}
    data["live_stick"] = {}
    for mode in MODES[:3]:
        rows = [r for r in runs if "live_stick" in r["eval"].get(mode,{}).get("audit",{})]
        counts = {k:sum(r["eval"][mode]["audit"]["live_stick"][k] for r in rows)
                  for k in ("stuck","eligible")}
        paired = {k:statistics.mean(r["degradation"][mode][k]-r["degradation"]["q115_nearest"][k]
                                    for r in rows) for k in ("bpb_1x","bpb_4x","recall_1")}
        data["live_stick"][mode] = dict(**counts,fraction=counts["stuck"]/counts["eligible"],
                                        n=len(rows),delta_from_nearest=paired)
    scalar = [r["eval"]["q115_nearest"]["audit"]["r_stick"] for r in runs if r["arm"]!="L3"]
    data["scalar_null"] = {k:sum(x[k] for x in scalar) for k in scalar[0]}
    pairs = [v for item in data["calibration"].values() for v in item["heldout"].values()]
    data["matches"] = sum(p["matched"] for p in pairs)
    data["strict_matches"] = sum(p["strict_match"] for p in pairs)
    data["contracting_pairs"] = sum(max(p["l1_lambda"],p["l4_lambda"]) < 0 for p in pairs)
    data["comparisons"] = {}
    flags = {}
    for s in seeds:
        a,b,c,d,e = [lookup[s,f"L{i}"]["metrics"] for i in range(1,6)]
        precision = lookup[s,"L1"]["degradation"].values()
        fit = data["calibration"][str(s)]
        matched = all(x["matched"] for x in fit["heldout"].values())
        exit5 = lookup[s,"L5"]["exit"]
        data["comparisons"][str(s)] = dict(
            l1_minus_rope={k:a[k]-c[k] for k in ("bpb_1x","bpb_4x","recall_1","recall_minus_perm")},
            l1_minus_l5={k:a[k]-e[k] for k in ("bpb_1x","bpb_4x","ood_4","ood_12","recall_1")},
            beats_rope_both=a["bpb_1x"]<c["bpb_1x"] and a["bpb_4x"]<c["bpb_4x"])
        flags[str(s)] = dict(
            G1=a["bpb_1x"]-c["bpb_1x"]<=.08 and c["bpb_4x"]-a["bpb_4x"]>=.15,
            G2=matched and all(fit["dt_2p5_finite"].values()) and (
                a["ood_12"]-d["ood_12"]>=.05 or d["bpb_4x"]-a["bpb_4x"]>=.03),
            G3=all(x["max_bpb_loss"]<=.01 and x["max_accuracy_loss"]<=.005 for x in precision)
               and all(lookup[s,arm]["saturations"]==0 for arm in arms),
            G4=a["recall_1"]>=.95 and a["recall_4"]>=.8 and b["recall_1"]<=.15
               and max(a["permutation"],a["decoy_1"])<=.10,
            G5=all(lookup[s,arm]["updates"]==1200 and lookup[s,arm]["train_seconds"]<=75
                   and lookup[s,arm]["tokens_per_s"]>=60000 and lookup[s,arm]["nonfinite"]==0
                   and lookup[s,arm]["peak_reserved_bytes"]<=2.5*2**30 for arm in arms)
               and data["elapsed_s"]<=1100 and data["telemetry"]["peak_vram_mib"]<=2560
               and a["tokens_per_s"]>=150000 and data["teardown_verified"],
            exit_control=exit5["condition_number"]>1 and abs(exit5["determinant"]-1)>1e-6
               and a["ood_12"]-e["ood_12"]>=.05 and a["ood_12"]-a["ood_4"]>=.03
               and a["id_4"]-e["id_4"]>=-.01 and all(a["id_4"]-a[f"id_{k}"]<=.01 for k in (8,12)))
    data["seed_flags"] = flags
    data["gates"] = {k:"PASS" if all(row[k] for row in flags.values()) else "FAIL"
                     for k in next(iter(flags.values()))}
    kills = {}
    for s in seeds:
        a,b,c,d = [lookup[s,f"L{i}"]["metrics"] for i in range(1,5)]
        kills[str(s)] = dict(
            bytes=a["bpb_1x"]-c["bpb_1x"]>.15 or a["bpb_4x"]>c["bpb_4x"],
            recall=a["recall_1"]<.85 or a["decoy_1"]>.15 or a["recall_1"]-b["recall_1"]<.50,
            precision=any(x["max_bpb_loss"]>.05 or x["max_accuracy_loss"]>.02
                          for x in lookup[s,"L1"]["degradation"].values()),
            stability=any(a[f"{task}_4"]-a[f"{task}_{k}"]>.03 for k in (8,12) for task in ("id","ood")),
            phase=(sum(a[f"ood_{k}"]-d[f"ood_{k}"] for k in (8,12))/2<=.015
                   if all(x["matched"] for x in data["calibration"][str(s)]["heldout"].values()) else None))
    data["hard_failures"] = kills
    data["track_gates"] = {k:"PASS" if x["passed"] else "FAIL" for k,x in data["track_e"].items()}
    complete = all(r["updates"]==1200 for r in runs) and data["teardown_verified"]
    failed = any(any(v.values()) for v in kills.values())
    passed = all(v=="PASS" for v in data["gates"].values()) and all(x["passed"] for x in data["track_e"].values())
    data["verdict"] = ("FALSIFIED" if failed else "PROMOTE" if passed else "PARTIAL") if complete else "PARTIAL"


def table(header,rows):
    return ["| "+" | ".join(map(str,line))+" |" for line in (header,["---"]*len(header),*rows)]+[""]


def validate(d):
    import hashlib
    def require(ok, msg):
        if not ok:
            raise RuntimeError(msg)
    for name,digest in d["source_sha256"].items():
        require(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==digest, f"Source mismatch {name}")
    for seed in d["seeds"]:
        rows = [r for r in d["runs"] if r["seed"]==seed]
        require(len(rows)==5 and len({r["training_sha256"] for r in rows})==1, "data mismatch")
    require(set(d["track_e"])=={f"E{i}" for i in range(6)}, "Track E incomplete")
    for r in d["runs"]:
        require(r["tokens"]==r["updates"]*8192 and len(r["gradient_norms"])==r["updates"],"schedule mismatch")
        require(all(r["steps"][t]==len(r["losses"][t])==r["updates"]//3 for t in ("T1","T2","T3")),
                "task count mismatch")
        require(abs(r["energy_j_per_tok"]*r["tokens"]-r["energy_wh_run"]*3600)<1.e-6,
                "energy unit mismatch")
        required = set(MODES)|{"fp32"}
        if r["arm"] in ("L2","L3"):
            required.remove("row_pow2")
        if r["arm"]=="L3":
            required -= {"q115_truncate","feedback"}
        require(set(r["eval"])==required, "precision modes incomplete")
        for mode,e in r["eval"].items():
            require(set(e["T1"])=={"256","512","1024"}, "T1 missing length")
            t2 = {"recall_1"}
            if mode=="fp32" or r["arm"]=="L1":
                t2 |= {"recall_4","recall_8"}
            if mode=="fp32":
                t2 |= {"decoy_1","permutation"}
            require(set(e["T2"])==t2 and set(e["T3"])=={"id","ood"}, "missing controls")
            for task in ("T1","T2","T3"):
                for case,sub in e[task].items():
                    require(set(sub)==({"1","4","8","12"} if task=="T3" else {"4"}), "depth mismatch")
                    for cell in sub.values():
                        require(cell["n"]==(8192 if task=="T1" else 256) and
                                cell["accuracy"]==cell["correct"]/cell["n"], "bad eval quantum")
            if mode.startswith("q115") or mode in ("row_pow2","feedback"):
                sites = set(e["audit"])
                require({"linear_input","linear_weight","linear_output"} <= sites, "missing Linear")
                if r["arm"]!="L3":
                    require({"pcs_initial","pcs_store","live_stick","sphere_pcs"} <= sites, "missing PCS")
                    if r["arm"]!="L2":
                        require(("ewald_pow2" if mode=="row_pow2" else "ewald_q411") in sites,"missing Ewald")
        if r["arm"]=="L4":
            require(all(t["azimuthal"]==0. for t in r["tangent_energy"].values()), "gamma zero violation")


def documents(d):
    runs, summary, phase = d["runs"], d["summary"], d["phase_a"]
    board, stores = d["telemetry"], d["total_stores"]
    by_arm = {arm:[r for r in runs if r["arm"]==arm] for arm in summary}
    def mean(arm,k):
        return summary[arm][k]["mean"]
    def fmt(arm,k):
        return f'{mean(arm,k):.5f} ± {summary[arm][k]["std"]:.5f}'
    def values(m,keys,pattern=".5f"):
        return [format(m[k],pattern) for k in keys.split()]
    def rates(m,keys):
        return values(m, keys, ".3%")
    def signed(m,keys):
        return [f"{100*m[k]:+.3f}" for k in keys.split()]
    def gates(g):
        return " · ".join(f"{k} **{g[k]}**" for k in sorted(g))
    def meanrow(arm):
        m = {k:x["mean"] for k,x in summary[arm].items() if "mean" in x}
        rows = by_arm[arm]
        return [arm, f'{m["updates"]:.0f}', f'{m["tokens_per_s"]:,.0f}',
                *values(m,"bpb_1x bpb_4x"),f'{m["drift"]:+.5f}',
                *rates(m,"recall_1 permutation decoy_1"), *signed(m,"recall_minus_perm"),
                *rates(m,"ood_4"),f'{m["lambda_L"]:.4f}',sum(r["saturations"] for r in rows),
                sum(r["nonfinite"] for r in rows)]
    means = table(["Arm","Steps","tok/s","256","1024","Δ1024","Recall","Perm","Decoy","Gap pp","T3 OOD","λ","OOR","NaN/Inf"],
                  [meanrow(a) for a in summary])
    both = sum(v["beats_rope_both"] for v in d["comparisons"].values())
    title = f'**{d["verdict"]}** · {d["total_updates"]:,} updates across {len(runs)} runs · {d["elapsed_s"]:.2f} s'
    headline = (f'L1 beat RoPE at both lengths on {both}/3 seeds. Mean L1 − RoPE was '
                f'{mean("L1","bpb_1x")-mean("L3","bpb_1x"):+.5f} bpb at 256 and '
                f'{mean("L1","bpb_4x")-mean("L3","bpb_4x"):+.5f} bpb at 1024. '
                f'L1 recall minus permutation was {100*mean("L1","recall_minus_perm"):+.3f} pp '
                f'vs {100*mean("L3","recall_minus_perm"):+.3f} pp for RoPE.')
    matched = (f'L4 held-out contracting matches at 0.05 and 0.02 were {d["matches"]}/9 and '
               f'{d["strict_matches"]}/9. Both rates were negative in {d["contracting_pairs"]}/9 pairs.')
    audit = (f'{stores["saturation"]:,} OOR across {stores["values"]:,} audited values. '
             f'{sum(r["nonfinite"] for r in runs)} nonfinite observations.')
    stick = []
    ref = d["live_stick"]["q115_nearest"]["fraction"]
    for name,v in d["live_stick"].items():
        delta = v["delta_from_nearest"]
        stick.append(f'{name} stuck on {v["stuck"]:,}/{v["eligible"]:,} eligible writes '
                     f'({v["fraction"]:.6%}, {100*(v["fraction"]-ref):+.6f} pp vs nearest). '
                     f'Paired Δ1024 {delta["bpb_4x"]:+.7f} bpb and Δrecall {100*delta["recall_1"]:+.3f} pp.')
    energy = (f'NVML measured {board["mean_w"]:.2f} W and {d["campaign_wh"]:.4f} Wh over '
              f'{board["samples"]:,} samples, including {d["train_wh"]:.4f} Wh in training windows. '
              f'Peak board memory was {board["peak_vram_mib"]:.0f} MiB.')
    cleanup = (f'Teardown measured {d["torch_allocated_after_teardown_bytes"]} B allocated and '
               f'{d["torch_reserved_after_teardown_bytes"]} B reserved in PyTorch. NVML went from '
               f'{d["initial_gpu"]["used_mib"]} to {d["post_exit_gpu"]["used_mib"]} MiB '
               f'with {len(d["post_exit_gpu"]["compute_pids"])} compute processes left.')
    exitline = 'Trained L5 linear condition numbers in seed order were '+', '.join(
        f'{r["exit"]["condition_number"]:.5f}' for r in by_arm["L5"])+'.'
    over = max(d["elapsed_s"]-1100,0)
    budget = (f'The longest training window was {max(r["train_seconds"] for r in runs):.2f} s. '
              + (f'The end-to-end run exceeded 1,100 s by {over:.2f} s.' if over else
                 'The end-to-end run finished within 1,100 s.'))
    speed = (f'L1 throughput relative to RoPE was {mean("L1","tokens_per_s")/mean("L3","tokens_per_s")-1:+.2%}. '
             f'Board energy per token changed by {mean("L1","energy_j_per_tok")/mean("L3","energy_j_per_tok")-1:+.2%}.')
    recall_line = " ".join(
        f'{a} scored {sum(r["eval"]["fp32"]["T2"]["recall_1"]["4"]["correct"] for r in by_arm[a])}/768 '
        f'with the original prefix and {sum(r["eval"]["fp32"]["T2"]["permutation"]["4"]["correct"] for r in by_arm[a])}/768 after permutation.'
        for a in ("L1","L3"))
    readout_note = ("L1 missed the recall gate." if d["gates"]["G4"]!="PASS" else
                    "L1 met the recall and prefix-control thresholds.")
    receipt = ["# CrystalSpinor-0 Stage 2 · RTX 3080 Laptop",title,"",headline,readout_note,budget,"",gates(d["gates"]),
               gates(d["track_gates"]),"","Three-seed means at K4. λ averages T1–T3. OOR and nonfinite counts are totals.",
               "",*means,matched,exitline,audit,"",*["- "+s for s in stick],"",energy,
               "Mean W / mJ per token / tokens per J / Wh per run · " + " · ".join(
                   f'{a} {mean(a,"nvml_avg_power_w"):.2f} / {mean(a,"energy_j_per_tok")*1000:.5f} / '
                   f'{mean(a,"energy_tok_per_j"):.1f} / {mean(a,"energy_wh_run"):.4f}' for a in summary),
               cleanup,"","[Report](crystalspinor_v0/CRYSTALSPINOR_V0_STAGE2_REPORT.md) · [Measurements](crystalspinor_v0/STAGE2_VERDICT.json)"]
    report = ["# CrystalSpinor-0 Stage 2 · RTX 3080 Laptop","",title,"",headline,"",gates(d["gates"]),"",
              gates(d["track_gates"]),"",recall_line+" "+readout_note,"",audit,"",speed+" "+budget,"",
              "### What limited L1","",
              "The T1 result varied sharply across seeds. " + " ".join(
                  f'Seed {r["seed"]} had a maximum pre-clipping gradient norm of {r["gradient_summary"]["maximum"]:,.2f} '
                  f'and scored {r["metrics"]["bpb_1x"]:.5f} bpb at 256.' for r in by_arm["L1"]) +
              " This association does not identify which change caused the instability.","",
              f'{matched} The design cannot isolate a causal precession advantage on unmatched pairs. '
              f'The largest L1 precision losses were {max(v["max_bpb_loss"] for r in by_arm["L1"] for v in r["degradation"].values()):.6f} bpb '
              f'and {100*max(v["max_accuracy_loss"] for r in by_arm["L1"] for v in r["degradation"].values()):.4f} pp. '
              "The endpoint fixes address range errors. Rounding still changes task performance.","",
              "## Three-seed results","",
              "FP32 at K4. Δ1024 is bpb at 1024 minus bpb at 256. Gap is recall minus permutation. "
              "λ averages all three tasks. OOR and nonfinite counts sum over seeds.","",*means,
              "Each seed shared one list of 1,200 batches across the five models. The JSON records a SHA-256 digest over inputs, targets and positions per run. "
              "Updates cycled T1, T2 and T3 with batch and microbatch 32, sequence length 256 and four refinements. "
              "The optimizer was AdamW with cosine decay from 0.003, weight decay 0.01 and norm clipping at 1. "
              "CUDA graphs replayed the BF16 projection and FP32 geometry forward/backward passes. AdamW ran outside capture.",
              "",
              "T1 used the Stage-1C cached WikiText-2 split with 16,384 bytes reserved for calibration. "
              "The full horizon gives 3,276,800 T1 byte labels, 102,400 T2 labels and 102,400 T3 labels per model. "
              "Eight distinct random keys have independent values, with all eight queried in random order at positions 136 to 248 every 16 tokens. "
              "T3 packs eight independent 32-token expressions per sequence. Earlier slots are visible causally. "
              "The training budget alone cannot establish convergence.","",
              "### Training loss in nats per target","",
              "Means of the first and last 40 updates per task. Uniform T2 loss is ln(16) = 2.77259.",""]
    report += table(["Arm","Seed","T1 first","T1 last","T2 first","T2 last","T3 first","T3 last"],
                    [[r["arm"],r["seed"],*[f'{statistics.mean(r["losses"][task][sl]):.6f}'
                       for task in ("T1","T2","T3") for sl in (slice(40),slice(-40,None))]] for r in runs])
    report += ["The raw gradient norms below are measured before clipping. Large finite spikes can dominate the optimizer even when no NaN or Inf appears.",""]
    report += table(["Arm","Seed","Median norm","Maximum norm","Updates above 1","Share"],
                    [[r["arm"],r["seed"],*values(g,"median maximum",".6g"),g["clipped"],f'{g["clipped_fraction"]:.2%}']
                     for r in runs for g in [r["gradient_summary"]]])
    params = d["parameters"]
    report += ["## G1 · Byte modeling","",
               "The spin models apply a width-four depthwise convolution with three left pads before each block. "
               "Its initial taps are (0, 0, 0.5, 1). Each physical block adds 960 parameters. The mixer sigmoid starts at 0.5. "
               "L3 retains the original causal RoPE architecture. Trainable counts are "+
               ", ".join(f'{k} {v:,}' for k,v in params.items())+
               f'. The spread relative to the smallest model is {max(params.values())/min(params.values())-1:.3%}.',"",
               "Each seed scores the same 8,192 held-out byte positions at each length. The first table shows mean ± sample standard deviation.",""]
    report += table(["Arm","256 bpb","1024 bpb","Δ1024"],
                    [[a,*[fmt(a,k) for k in ("bpb_1x","bpb_4x","drift")]] for a in summary])
    report += table(["Arm","Seed","256 bpb","1024 bpb","Δ1024"],
                    [[r["arm"],r["seed"],*values(r["metrics"],"bpb_1x bpb_4x drift",".7f")] for r in runs])
    report += table(["Seed","L1 − RoPE 256","L1 − RoPE 1024","L1 − RoPE recall pp","L1 − RoPE prefix gap pp","Both bpb wins"],
                    [[s,*values(v,"bpb_1x bpb_4x","+.6f"),*signed(v,"recall_1 recall_minus_perm"),item["beats_rope_both"]]
                     for s,item in d["comparisons"].items() for v in [item["l1_minus_rope"]]])
    report += ["## G2 · Contraction and kick recovery","",matched,"",
               "A 0.01 radian tangent kick follows K4. RoPE uses an additive perturbation of norm 0.01 per triple. "
               "The held-out probe uses 256 sequences per task, length 256 for T1/T2 and 32 for T3. "
               "The distance ratio is the root mean square of equal-sized batch ratios after four further loops. "
               "λ = ln(ratio)/4 and recovery = 100 × (1 − ratio). Negative recovery means expansion.",""]
    report += table(["Arm","Seed","λ T1","λ T2","λ T3","Recovery T1 %","T2 %","T3 %"],
                    [[r["arm"],r["seed"],*values(r["lambda_L"],"T1 T2 T3"),
                      *values(r["kick_recovery_pct"],"T1 T2 T3",".3f")] for r in runs])
    report += ["L4 uses the ungained field norm for damping. State gain stays at one. "
               "With γ = 0 only the product of α scale and dt is identifiable. A separate grid per task and seed "
               "deduplicates equal products, then bisects sign changes on 16 disjoint calibration examples. "
               "The selected settings carry through all held-out evaluations. A match requires two negative rates. "
               "The stress column checks finite L1 and L4 readouts at 2.5× dt on T3.",""]
    report += table(["Seed","Task","α scale","dt","Fit λ1","Fit λ4","Held gap","≤.05","≤.02","Stress"],
        [[s,k,*values(f["selected"]["settings"],"alpha_scale dt",".6g"), f'{f["fit_target"]:.6f}',
          f'{f["selected"]["fit_lambda"]:.6f}', f'{v["abs_delta"]:.6f}',v["matched"],v["strict_match"],
          all(item["dt_2p5_finite"].values())] for s,item in d["calibration"].items()
         for k,f in item["tasks"].items() for v in [item["heldout"][k]]])
    report += ["### SpinorWY tangents","",
               "For a fixed axis n and output s′, the radial field derivative separates into orthogonal components. "
               "The squared energies are (dt α)² ‖n × s′‖² and (dt γ)² ‖n × s′‖². "
               "The table averages over spins, both blocks, four refinements and the 256 held-out sequences per task. "
               "These are local frozen-axis derivatives. The kick test also includes the dependence of the field on state.",""]
    report += table(["Arm","Seed","Task","Events","Mean ‖v_mer‖²","Mean ‖v_az‖²"],
                    [[r["arm"],r["seed"],k,f'{v["n"]:,}',*values(v,"meridian azimuthal",".8g")]
                     for r in runs for k,v in r["tangent_energy"].items()])
    report += ["## G3 · Quantization and stability","",audit,"",
               "OOR counts compare unrounded values to both storage endpoints. Linear tensors and dynamic Ewald rows "
               "use dyadic scales checked directly against both endpoints. Static Ewald uses [−8, 8 − 2⁻¹¹]. "
               "Sphere boundaries use signed Q2.14. The Q1.15 spinor has radius R = 1 − 2⁻¹⁴ at initialization "
               "and chunk normalization. Intermediate radial growth is limited to R before adding feedback. "
               "A half-LSB feedback error still leaves 2⁻¹⁶ below the positive endpoint. "
               "Hopf projection is invariant to this positive rescaling before rounding. "
               "W8A8 uses 128-wide padded weight groups and dynamic activation scales. "
               "The convolution and exit maps use floating-point arithmetic. The audit covers the listed stores only.",""]
    report += table(["Site","Values","OOR","Nonfinite"],
                    [[k,*[f'{v[j]:,}' for j in ("values","saturation","nonfinite")]] for k,v in d["stores"].items()])
    report += ["Counts by arm and seed are OOR / audited writes. A dash denotes an absent store.",""]
    sites = ("linear","ewald_q411","ewald_pow2","sphere","pcs_initial","pcs_store","w8a8")
    report += table(["Arm","Seed",*sites],
                    [[r["arm"],r["seed"],*[f'{v["saturation"]:,} / {v["values"]:,}' if v else "—"
                      for k in sites for v in [r["stores"].get(k)]]] for r in runs])
    report += ["### Precision deltas by arm and seed","",
               "All deltas are mode minus FP32. T2 is single-needle at 1024. T3 is OOD at K4. "
               "Accuracy deltas and stability changes use percentage points. Worst loss uses all scored cells except K1 and the two prefix controls. "
               "FP32 runs every control. Precision includes all three T1 lengths, single-needle T2 and both T3 splits at all four depths. "
               "L1 also includes four- and eight-key precision. L3 lacks recurrent spin stores. L2 and L3 lack persistent banks.",""]
    report += table(["Arm","Seed","Mode","Δ256 bpb","Δ1024 bpb","ΔT2 pp","ΔT3 pp","Max bpb loss","Max pp loss"],
                    [[r["arm"],r["seed"],mode,*values(v,"bpb_1x bpb_4x","+.7f"),*signed(v,"recall_1 ood_4"),
                      f'{v["max_bpb_loss"]:.7f}',f'{100*v["max_accuracy_loss"]:.3f}']
                     for r in runs for mode,v in r["degradation"].items()])
    report += ["### Stability at n = 256","",
               "Each entry averages the three paired within-mode changes from K4 in percentage points. "
               "The JSON includes every seed. A single changed prediction shifts a seed by 0.390625 pp.",""]
    report += table(["Arm","Mode","ID K8","ID K12","OOD K8","OOD K12"],
                    [[a,mode,*[f'{100*statistics.mean(r["stability"][mode][k] for r in rows):+.3f}'
                                  for k in v]] for a,rows in by_arm.items() for mode,v in rows[0]["stability"].items()])
    scalar = d["scalar_null"]
    report += ["### Live R_stick","",
               "An eligible component had a nonzero previous code and a changed candidate before feedback. "
               "The numerator counts unchanged final codes among these writes. Counts pool the 12 trained spin models. "
               "L1 contributes additional multi-key trials. Metric differences average paired checkpoint deltas.","",
               *["- "+s for s in stick],"",
               f'The scalar control on {scalar["rates"]:,} nearest-mode rates retained codes 1 and 2 on '
               f'{scalar["nearest_code1"]:,} and {scalar["nearest_code2"]:,} trials under nearest-even, '
               f'and {scalar["truncate_code1"]:,} and {scalar["truncate_code2"]:,} under truncation.',"",
               "## G4 · Long-range recall and hierarchical reasoning","",
               "T2 uses 256 sequences per condition at length 1024. Permutation shuffles the first 44 bytes between rows. "
               "Decoy independently redraws written values. Both preserve the query and old target of the single-needle set. "
               "Chance is 6.25%. A small drift in byte loss cannot establish prefix memory. "
               "T3 balances XOR and mod-5 addition with 128 examples each. The chance average is 35.0%. "
               "Depths 1–4 are in distribution and 5–8 are held out.","",
               "The Ewald bias is −4. At a zero input logit before bias, the isotropic distractor model predicts "
               "(1 − sigmoid(−4)/32)⁹⁶⁰ = 58.29% retention. The dyadic approximation β = 1/64 gives "
               "(2047/2048)⁹⁶⁰ = 62.57%. Neither predicts a measured retention rate for trained keys.",""]
    report += table(["Arm","Seed","1 key","4 keys","8 keys","Perm","Decoy","1 − perm pp","1 − decoy pp"],
                    [[r["arm"],r["seed"],*rates(m,"recall_1 recall_4 recall_8 permutation decoy_1"),
                      *signed(m,"recall_minus_perm recall_minus_decoy")] for r in runs for m in [r["metrics"]]])
    report += table(["Arm","Seed","ID K4","OOD K1","OOD K4","OOD K8","OOD K12","K4 − chance pp"],
                    [[r["arm"],r["seed"],*rates(m,"id_4 ood_1 ood_4 ood_8 ood_12"),f'{100*m["ood_4"]-35:+.3f}']
                      for r in runs for m in [r["metrics"]]])
    report += ["## Exit control","",exitline,"",
               "L1 applies Cayley rotations at readout. L5 applies twelve unconstrained 4×4 maps repeated four times "
               "across the workspace and reprojects triples onto the sphere inside each loop. Both exits have 192 parameters. "
               "The condition number and determinant describe the full linear part before projection. "
               "Differences are L1 minus L5. A negative bpb difference favors L1.",""]
    report += table(["Seed","κ L1","κ L5","det L5","Δ256","Δ1024","ΔT2 pp","ΔOOD K4 pp","ΔOOD K12 pp"],
                    [[b["seed"],f'{a["exit"]["condition_number"]:.8f}',f'{b["exit"]["condition_number"]:.6f}',
                      f'{b["exit"]["determinant"]:.7g}',*values(v,"bpb_1x bpb_4x","+.6f"),
                      *signed(v,"recall_1 ood_4 ood_12")] for a,b in zip(by_arm["L1"],by_arm["L5"])
                     for v in [d["comparisons"][str(b["seed"])]["l1_minus_l5"]]])
    report += ["## G5 · Throughput, energy and cleanup","",energy,"",cleanup,"",
               "The guard used 12 GiB minimum host memory, idle GPU 0, a 50 MiB idle threshold and a 1,350 s timeout. "
               "Training windows exclude batch construction, graph setup and evaluation. Gross board power was sampled every "
               "100 ms via nvidia-smi and integrated by trapezoids with nearest endpoint extension. "
               "The VRAM column is sampled board usage. Reserved is the allocator high-water mark. "
               "Finite checks include loss, gradient norm, final weights, evaluated states, margins and audited candidates.",""]
    report += table(["Arm","Mean W","Mean mJ/tok","Mean tok/J","Mean Wh/run","Max board MiB"],
                    [[a,f'{mean(a,"nvml_avg_power_w"):.3f}',f'{1000*mean(a,"energy_j_per_tok"):.6f}',
                      f'{mean(a,"energy_tok_per_j"):.1f}',f'{mean(a,"energy_wh_run"):.5f}',
                      f'{max(r["peak_vram_mib"] for r in rows):.0f}'] for a,rows in by_arm.items()])
    report += table(["Arm","Seed","Updates","s","tok/s","VRAM MiB","Reserved MiB","W","mJ/tok","tok/J","Wh","OOR","NaN/Inf"],
                    [[r["arm"],r["seed"],r["updates"],f'{r["train_seconds"]:.3f}',f'{r["tokens_per_s"]:,.1f}',
                      f'{r["peak_vram_mib"]:.0f}',f'{r["peak_reserved_bytes"]/2**20:.1f}',f'{r["nvml_avg_power_w"]:.2f}',
                      f'{r["energy_j_per_tok"]*1000:.6f}',f'{r["energy_tok_per_j"]:.2f}',f'{r["energy_wh_run"]:.6f}',
                      r["saturations"],r["nonfinite"]] for r in runs])
    report += ["## Phase A and Track E","",
               f'The three isolated CPU variants passed {len(d["cpu"])} of 3 times. '
               f'GPU parity covered {len(phase["errors"])} short and {len(phase["long_parity"])} long checks '
               f'with maximum errors {max(phase["errors"].values()):.5g} and {max(phase["long_parity"].values()):.5g}. '
               f'The largest eager vs graph difference was {max(phase["graph_parity"].values()):.5g}. '
               f'The 10-update L1 benchmark reached {phase["benchmark"]["tokens_per_s"]:,.1f} tok/s. '
               f'Peak board memory was {phase["telemetry"]["peak_vram_mib"]:.0f} MiB. '
               f'Phase A cleanup verified = {phase["teardown_verified"]}.',"",
               "Track E uses deterministic fixtures. Streaming carries include three prior inputs per block and loop.",""]
    labels = {"E0":"Zero bank rollback","E1":"Decaying bank rollback","E2":"Static-key read order",
              "E3":"Quantized carry rollback","E4":"Rounding control at q = 4/5","E5":"Moving-field convergence"}
    report += table(["Probe","Test","Result","Evidence"],
                    [[k,labels[k],d["track_gates"][k],
                      f'Exact replay, max logit gap {v["whole_sequence_max_logit_error"]:.6g}'
                      if "whole_sequence_max_logit_error" in v else "Overwrite exact, wrong order detected" if k=="E2"
                      else "Nearest keeps −2…2, truncation reaches zero" if k=="E4"
                      else ", ".join(f'{x:.6g}' for x in v["moving_field_gamma0_errors"])]
                     for k,v in sorted(d["track_e"].items())])
    report += ["## Decision rules","",
               "The Stage-1C cutoffs apply unless the Stage-2 budget supersedes them. Promotion requires all seeds and Track E.",
               "",
               "- G1 allows at most 0.08 bpb tax at 256 and requires at least 0.15 bpb advantage at 1024. The direct both-length comparison is reported separately.",
               "- G2 requires all three contracting matches per seed at 0.05, finite stress and either 5 pp OOD K12 gain or 0.03 bpb long-context gain.",
               "- G3 requires zero OOR on all arms and L1 losses at most 0.01 bpb and 0.5 pp on scored precision cells.",
               "- G4 requires L1 single-key ≥95%, four-key ≥80%, L2 single-key ≤15% and each L1 null ≤10%.",
               "- G5 requires 1,200 updates within 75 s per training window, ≥60K tok/s across arms, ≥150K on L1, ≤2.5 GiB, finite checks, verified teardown and ≤1,100 s overall.",
               "- Exit control requires a non-isometric L5 map, L1 K12 OOD gains ≥5 pp over L5 and ≥3 pp over its own K4, and ≤1 pp ID loss against L5 at K4 or across L1 depths.",
               "",
               "A complete schedule is falsified by any legacy hard failure. Byte thresholds are a 256 tax above 0.15 bpb or any 1024 loss against RoPE. "
               "Recall thresholds are below 85%, decoy above 15% or a lead below 50 pp over L2. Precision losses above 0.05 bpb or 2 pp and T3 stability losses above 3 pp also qualify. "
               "The phase test applies only when all three tasks match and requires more than 1.5 pp average K8/K12 OOD gain. "
               "A missed promotion threshold without a hard failure or an incomplete schedule gives PARTIAL.",""]
    report += table(["Seed","Missed promotion gates","Hard failures","Unmatched phase"],
                    [[s,", ".join(k for k,v in flags.items() if not v) or "none",
                      ", ".join(k for k,v in d["hard_failures"][s].items() if v) or "none",
                      d["hard_failures"][s]["phase"] is None] for s,flags in d["seed_flags"].items()])
    report += ["[Raw measurements and reductions](STAGE2_VERDICT.json) · [Coordinator receipt](../CRYSTALSPINOR_V0_STAGE2_RECEIPT.md)"]
    return report, receipt


def finalize(data):
    reduce_rows(data)
    report, receipt = documents(data)
    if len(receipt)>35:
        raise RuntimeError("Receipt length exceeded")
    for path, content in ((VERDICT,json.dumps(data,allow_nan=False,indent=2)),
                          (REPORT,"\n".join(report)),(RECEIPT,"\n".join(receipt))):
        temp = path.with_suffix(".tmp")
        temp.write_text(content+"\n")
        temp.replace(path)
    print(data["verdict"], data["gates"], data["track_gates"],flush=True)


if __name__=="__main__":
    finalize(json.loads(VERDICT.read_text()))
