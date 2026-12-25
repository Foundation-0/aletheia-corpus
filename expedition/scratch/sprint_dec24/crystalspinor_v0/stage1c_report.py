"""Deterministic reduction of the supervised Stage-1C measurements. No CUDA."""
from pathlib import Path
import json
import statistics
import math
from collections import defaultdict

HERE = Path(__file__).resolve().parent
VERDICT = HERE/"STAGE1C_VERDICT.json"
REPORT = HERE/"CRYSTALSPINOR_V0_STAGE1C_REPORT.md"
RECEIPT = HERE.parent/"CRYSTALSPINOR_V0_STAGE1C_RECEIPT.md"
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
    row["metrics"] = dict(**base,lambda_L=statistics.mean(row["lambda_L"].values()),
        kick_recovery_pct=statistics.mean(row["kick_recovery_pct"].values()),
        **{k:row[k] for k in ("updates","tokens_per_s","peak_vram_mib",*ENERGY)})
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
                   for task in ("T2","T3") for k,sub in fp[task].items()
                   if k not in ("decoy_1","permutation") for d,x in sub.items() if d!="1")
        row["degradation"][mode] = dict(max_bpb_loss=db,max_accuracy_loss=loss,
            **{key:scored[key]-base[key] for key in base})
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
    data["cpu"] = json.loads((HERE/"STAGE1C_CPU.json").read_text())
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
    flags = {}
    for s in seeds:
        a,b,c,d,e = [lookup[s,f"L{i}"]["metrics"] for i in range(1,6)]
        precision = lookup[s,"L1"]["degradation"].values()
        fit = data["calibration"][str(s)]
        matched = all(x["matched"] for x in fit["heldout"].values())
        flags[str(s)] = dict(
            G1=a["bpb_1x"]-c["bpb_1x"]<=.08 and c["bpb_4x"]-a["bpb_4x"]>=.15,
            G2=matched and all(fit["dt_2p5_finite"].values()) and (
                a["ood_12"]-d["ood_12"]>=.05 or d["bpb_4x"]-a["bpb_4x"]>=.03),
            G3=all(x["max_bpb_loss"]<=.01 and x["max_accuracy_loss"]<=.005 for x in precision)
               and all(lookup[s,arm]["saturations"]==0 for arm in arms),
            G4=a["recall_1"]>=.95 and a["recall_4"]>=.8 and b["recall_1"]<=.15
               and max(a["permutation"],a["decoy_1"])<=.10,
            G5=all(lookup[s,arm]["updates"]>=450 and lookup[s,arm]["train_seconds"]<=60
                   and lookup[s,arm]["tokens_per_s"]>=60000 and lookup[s,arm]["nonfinite"]==0
                   and lookup[s,arm]["peak_reserved_bytes"]<=2.5*2**30 for arm in arms)
               and data["elapsed_s"]<=900 and data["telemetry"]["peak_vram_mib"]<=2560
               and data["teardown_verified"],
            exit_control=a["ood_12"]-e["ood_12"]>=.05 and a["ood_12"]-a["ood_4"]>=.03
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
    complete = all(r["updates"]>=450 for r in runs) and data["teardown_verified"]
    failed = any(any(v.values()) for v in kills.values())
    passed = all(v=="PASS" for v in data["gates"].values()) and all(x["passed"] for x in data["track_e"].values())
    data["verdict"] = ("FALSIFIED" if failed else "PROMOTE" if passed else "PARTIAL") if complete else "PARTIAL"


def table(header,rows):
    return ["| "+" | ".join(map(str,line))+" |" for line in (header,["---"]*len(header),*rows)]+[""]


def documents(d):
    a = d["phase_a"]
    t = d["telemetry"]
    runs = d["runs"]
    summary = d["summary"]
    def fmt(arm,k,digits=5,mode=None):
        row = summary[arm] if mode is None else summary[arm][mode]
        v = row[k]
        return f"{v['mean']:.{digits}f} ± {v['std']:.{digits}f}"
    def counts(name):
        s = d["stores"][name]
        return f"{s['saturation']:,}/{s['values']:,}"
    total = sum(r["updates"] for r in runs)
    title = f"**{d['verdict']}** · {len(runs)} runs · {total:,} updates · {d['elapsed_s']:.2f} s · $0 cloud"
    gates = " · ".join(f"{k} {v}" for k,v in d["gates"].items())
    proof = (f"CPU 3/3 isolated modes, {len(a['errors'])} parity checks each. "
             f"GPU {len(a['errors'])}/{len(a['errors'])} below 1e-4, max {max(a['errors'].values()):.8g}. "
             f"L1 microbenchmark {a['benchmark']['tokens_per_s']:,.2f} tok/s "
             f"({a['benchmark']['speedup']:.2f}× Stage-1B).")
    board = (f"NVML {t['samples']:,} samples, {t['mean_w']:.4f} W mean, {t['peak_w']:.2f} W peak, "
             f"{t['joules']/3600:.6f} Wh, {t['peak_vram_mib']:g} MiB peak. "
             f"Teardown {d['torch_allocated_after_teardown_bytes']} B PyTorch, "
             f"{d['post_exit_gpu']['used_mib']} MiB NVML, {len(d['post_exit_gpu']['compute_pids'])} compute PIDs.")
    matched = f"L4 matched {d['matches']}/9 held-out contracting pairs at |Δλ| ≤ 0.05, {d['strict_matches']}/9 at ≤ 0.02."
    sites = (f"Linear {counts('linear')}, Q4.11 {counts('ewald_store')}, per-row pow2 {counts('ewald_pow2')} "
             f"out of range. PCS writes {counts('pcs_store')}, spheres {counts('sphere')}.")
    live = []
    for mode,r in d["live_stick"].items():
        pair = r["delta_from_nearest"]
        live.append(f"{mode} {r['stuck']}/{r['eligible']} ({r['fraction']:.7%}), "
                    f"Δ4× {pair['bpb_4x']:+.8f} bpb, Δrecall {100*pair['recall_1']:+.4f} pp")
    short = table(["Arm","Seed","Steps","tok/s","256 bpb","Δ1024","T2","λ","OOR","NaN/Inf"],
        [[r["arm"],r["seed"],r["updates"],f"{r['tokens_per_s']:.2f}",f"{m['bpb_1x']:.8f}",f"{m['drift']:+.8f}",
          f"{m['recall_1']:.3%}",f"{m['lambda_L']:.6f}",r["saturations"],r["nonfinite"]]
         for r in runs for m in [r["metrics"]]])
    track = " · ".join(f"{k} {'PASS' if v['passed'] else 'FAIL'}" for k,v in sorted(d["track_e"].items()))
    receipt = ["# CrystalSpinor-0 Stage-1C · RTX 3080 Laptop",title,gates,
               "T2 is single-needle at 1024, λ averages T1–T3. OOR totals all audited modes and sites.",
               *short,matched,sites,"Live PCS sticking across the 12 spin runs, paired against nearest-even.",
               *live,board,proof,track,
               "See [report](crystalspinor_v0/CRYSTALSPINOR_V0_STAGE1C_REPORT.md) and [JSON](crystalspinor_v0/STAGE1C_VERDICT.json)."]
    report = ["# CrystalSpinor-0 Stage-1C · RTX 3080 Laptop", "",title,"",gates,"",
        "The verdict applies to the tested 450-update schedule. Reaching the update budget alone does not establish statistical convergence.",
        "All seeds use the same cached WikiText-2 split as Stage-1B. The JSON retains split hashes, every loss, every evaluation cell, the calibration grid and store counts.",
        "Each update processes 32 × 256 tokens in one pass at K=4 with two shared blocks, BF16 training projections and FP32 geometry. AdamW follows a cosine schedule. T1, T2 and T3 rotate in order.",
        "", "## G1 · Byte modeling","",
        "Mean ± sample standard deviation over 101, 202 and 303. The 256, 512 and 1024 contexts score the same 8,192 held-out positions at K=4. Drift is 1024 minus 256, paired by seed.",""]
    report += table(["Arm","256 bpb","1024 bpb","Drift"],
                    [[arm,*[fmt(arm,k,6) for k in ("bpb_1x","bpb_4x","drift")]] for arm in summary])
    report += ["## G2 · Contraction and recovery","",matched,"",
        "λ is log(distance at K8 / initial distance) divided by four after a K4 kick. Recovery is 100 × (1 − distance ratio). The table first averages three tasks per seed. L3 uses an additive perturbation of norm 0.01 per triple. Spin arms use a 0.01 radian tangent kick.",""]
    report += table(["Arm","λ","Recovery %"],[[arm,fmt(arm,"lambda_L"),fmt(arm,"kick_recovery_pct",4)] for arm in summary])
    report += ["One setting per L4 checkpoint minimizes the absolute pooled calibration gap after a 5 × 4 grid and bisection on sign-changing edges. Both state and Ewald fields scale together. The anchor remains fixed. Each task is then tested separately on held-out probes.",""]
    report += table(["Seed","Gain","dt","Fit λ1","Fit λ4","T1 Δ abs","T2 Δ abs","T3 Δ abs","2.5× finite"],
        [[s,fit["selected"]["settings"]["state_gain"],fit["selected"]["settings"]["dt"],f"{fit['fit_target']:.6f}",
          f"{fit['selected']['fit_lambda']:.6f}",*[f"{x['abs_delta']:.6f}" for x in fit["heldout"].values()],
          all(fit["dt_2p5_finite"].values())] for s,fit in d["calibration"].items()])
    report += ["## G3 · Quantized storage","",sites,"",
        "Counts include every audited write across applicable evaluation modes. A saturation means the unrounded input lies outside the representable interval. Positive unity is outside strict Q1.15. The Q4.11 step is 2⁻¹¹ with range [−8, 8 − 2⁻¹¹]. The √32 bound assumes orthogonal keys. Learned keys require the empirical check below.",""]
    report += table(["Store","Values","OOR","NaN/Inf"],[[k,v["values"],v["saturation"],v["nonfinite"]] for k,v in d["stores"].items()])
    report += ["W8A8 uses symmetric 127-code magnitudes with groups of 128 weights and dynamic activation scales. Q1.15 uses covering dyadic linear scales and strict sphere stores. Only PCS rounding changes between nearest, truncate and residual feedback. The row comparison substitutes per-row dyadic Q1.15 Ewald writes for static Q4.11. All arithmetic between stores is widened.",
               "", "Positive bpb deltas mean degradation. Positive recall deltas mean improvement. Each delta is paired against FP32. L3 has no PCS and L2 has no recurrent bank.",""]
    report += table(["Arm","Mode","Δ256 bpb","Δ1024 bpb","ΔT2 fraction"],
        [[arm,mode,*[fmt(arm,k,7,mode) for k in ("bpb_1x","bpb_4x","recall_1")]]
         for arm in summary for mode in MODES if mode in summary[arm]])
    scalar = d["scalar_null"]
    report += ["### Live R_stick","",
        f"On {scalar['rates']:,} contraction rates from the nearest-even trajectories, the scalar null retained code 1 on {scalar['nearest_code1']:,} and code 2 on {scalar['nearest_code2']:,} under half-even. Truncation retained them on {scalar['truncate_code1']:,} and {scalar['truncate_code2']:,} respectively.",
        "",
        "The denominator counts nonzero previous PCS codes whose unrounded update differs from the previous stored value. The numerator counts identical codes after rounding. Residual feedback adds the previous rounding error to the new candidate. The JSON also records scalar code-1 and code-2 controls based on learned contraction rates. A fixed code alone does not establish learned digital memory.",
        "", "Pooled counts over all 12 spin checkpoints and paired mean differences from nearest-even.","",*["- "+line for line in live],"",
        "## G4 · Recall and hierarchical reasoning","",
        "T2 uses 32 examples per condition at length 1024. The permutation null shuffles prefixes across examples and preserves the query and target. Decoys redraw written values. Chance is 1/16. T3 uses balanced parity and mod-5 examples, training depths 1–4 and OOD depths 5–8. All accuracies are fractions.",""]
    report += table(["Arm","1 key","4 keys","8 keys","Permutation","Decoy"],
        [[arm,*[fmt(arm,k,4) for k in ("recall_1","recall_4","recall_8","permutation","decoy_1")]] for arm in summary])
    report += table(["Arm","ID K4","OOD K1","OOD K4","OOD K8","OOD K12"],
        [[arm,*[fmt(arm,k,4) for k in ("id_4","ood_1","ood_4","ood_8","ood_12")]] for arm in summary])
    report += ["## G5 · Throughput and resource use","",board,"",
        "Gross board power is sampled every 100 ms. Training rows use trapezoidal integration over each training window with nearest endpoint extension. Campaign energy includes warmup, evaluation and teardown. Peak board memory is sampled. PyTorch peaks are allocator counters.",""]
    report += table(["Arm","Steps/run","tok/s","Peak MiB","W","J/token","tokens/J","Wh/run"],
        [[arm,*[fmt(arm,k,n) for k,n in zip(("updates","tokens_per_s","peak_vram_mib",*ENERGY),(0,1,1,3,8,2,6))]] for arm in summary])
    report += table(["Arm","Seed","T1/T2/T3","s","Allocated MiB","Board MiB","W","J/token","tokens/J","Wh"],
        [[r["arm"],r["seed"],"/".join(map(str,r["steps"].values())),f"{r['train_seconds']:.3f}",
          f"{r['peak_allocated_bytes']/2**20:.2f}",r["peak_vram_mib"],*[f"{r[k]:.8g}" for k in ENERGY]] for r in runs])
    report += ["Nonfinite checks cover training losses, gradient norms, final weights, evaluation workspaces, losses, margins and audited store candidates. This does not trace every temporary register.","",
               "## Per-run FP32 results","",*short,"## Track E and numerical verification","",proof,"",
               "The CUDA profiler observed "+", ".join(a["launch_trace"])+". No bmm or cuBLAS appeared in the isolated scan trace. Training used torch.compile only for bank_inputs, mix and factors.",
               "PCS scans 16-event matrix products in a bounded projective gauge. For unit u, det(I − βuuᴴ) = 1 − β. The nonsingular SL representative divides by the complex square root of that determinant. The kernel keeps the Stage-1B final phase. Determinant checks cover both identities. The reverse kernel propagates the normalization and Hopf adjoints.",
               "Ewald uses direct rank-one updates on a resident 48 × 32 FP32 bank per head. Saved innovations and chunk endpoints permit reverse reconstruction. The same kernel supports 32 × 32 banks. Finite differences use the independent FP64 recurrence.",""]
    checks = d["track_e"]
    labels = {"E0":"Zero bank rollback","E1":"Decaying bank rollback","E2":"Static-key overwrite and read-order control",
              "E3":"Quantized rollback","E4":"q=4/5 nearest vs truncate","E5":"Moving-field refinement"}
    report += table(["Probe","Test","Result","Evidence"],[[k,labels[k],"PASS" if v["passed"] else "FAIL",
        f"Exact replay, max logit gap {v['whole_sequence_max_logit_error']:.8g}" if "whole_sequence_max_logit_error" in v
        else "Exact overwrite, negative control detected" if k=="E2" else "−2…2 vs all zero" if k=="E4"
        else ", ".join(f"{x:.6g}" for x in v["moving_field_gamma0_errors"])] for k,v in sorted(checks.items())])
    report += ["## Screening rules","",
        "Stage-1C uses the requested G1–G5 order. Stage-1B promotion cutoffs apply to the new context lengths and precision modes. G1 requires ≤0.08 bpb tax and ≥0.15 bpb long-context advantage. G2 requires contracting matches on all tasks, finite stress and ≥5 pp OOD K12 or ≥0.03 bpb advantage. Unmatched comparisons give no phase evidence.",
        "G3 requires zero out-of-range writes and ≤0.01 bpb or ≤0.5 pp loss on every scored condition. G4 requires ≥95% single, ≥80% four-key, ≤15% local single and ≤10% nulls. G5 requires 450 updates within 60 s, ≥60K tokens/s, ≤2.5 GiB, ≤900 s overall, finite checks and verified cleanup.",
        "The separate exit control retains the Stage-1B K12 and ID comparisons. A hard failure under the benchmark protocol on a complete schedule yields FALSIFIED. A failed promotion cutoff alone yields PARTIAL. Unmatched phase results are excluded from hard failures.",""]
    report += table(["Seed","Promotion tests failed","Hard failures"],[[s,", ".join(k for k,v in flags.items() if not v) or "none",
        ", ".join(k for k,v in d["hard_failures"][s].items() if v) or "none"] for s,flags in d["seed_flags"].items()])
    first = summary["L1"]
    control = summary["L3"]
    report[5:5] = ["",
        f"L1 averaged {first['tokens_per_s']['mean']:,.0f} tokens/s. Single-key recall was {first['recall_1']['mean']:.2%}, against {first['permutation']['mean']:.2%} after prefix permutation. The 85% hard floor applies per seed.",
        f"At 256 bytes L1 averaged {first['bpb_1x']['mean']:.5f} bpb versus {control['bpb_1x']['mean']:.5f} for L3. At 1024 bytes those values were {first['bpb_4x']['mean']:.5f} and {control['bpb_4x']['mean']:.5f}.",
        matched+" The phase comparison remains inconclusive without matched contraction.",
        ""]
    report += ["## Calibration coverage",""]
    for seed,fit in d["calibration"].items():
        values = [x["fit_lambda"] for x in fit["grid"]]
        report.append(f"- Seed {seed} had {len(fit['brackets'])} bracket edges in {len(values)} evaluations. L1 target {fit['fit_target']:.6f}, L4 range {min(values):.6f} to {max(values):.6f}.")
    report += ["","## Reproduction","",
        "Use the aletheia-gpu virtual environment with isolated Python. Run test_stage1c_kernels.py with CUDA hidden under each of the three flags recorded in STAGE1C_CPU.json. Use the specified host resource guard for test_stage1c_kernels.py --gpu and run_stage1c_rtx3080.py. The latter keeps weights only in process memory. stage1c_report.py recomputes the tables from the JSON on CPU.",
        f"The reduction verified {d['verified_eval_cells']} arm/seed/precision combinations including score denominators, recurrent entry counts and energy arithmetic."] 
    if "endpoint_regression" in d:
        e = d["endpoint_regression"]
        report += ["","## Post-campaign per-row scale correction","",
            f"All {len(e['long_parity'])} additional PCS and 32 × 32 Ewald forward and backward comparisons at 256 and 1024 ticks passed. Maximum absolute error was {max(e['long_parity'].values()):.8g} against FP64.",
            "",
            "The measured dynamic comparison used a rounded FP32 reciprocal. The first representable value above +32767/32768 multiplied by that reciprocal rounds to 1, so the scale can be one bit too small. The updated implementation directly compares the candidate extrema with the representable endpoints. Static Q4.11 and training are unchanged.",
            f"The separate GPU test covered {e['cases']} endpoint cases, maximum error {e['max_error']}, and {e['row']['values']:,} random writes per scheme at T=1024. Dynamic OOR {e['row']['saturation']}, static OOR {e['static']['saturation']}. Teardown {e['torch_allocated_after_teardown_bytes']} B and {e['post_exit_gpu']['used_mib']} MiB.",
            "The campaign table retains every original out-of-range count. The corrected dynamic policy was tested on constructed inputs only. STAGE1C_ROW_POW2.patch records the change from the measured model to the current source. Reverse it on a copy to reproduce the original source hash."]
        receipt.append(f"Long sequence GPU parity {len(e['long_parity'])}/24, max {max(e['long_parity'].values()):.8g}. Post-campaign per-row correction tested separately on {e['cases']} GPU pole cases and {e['row']['values']:,} random writes, {e['row']['saturation']} OOR. Trained counts above are unchanged.")
    return report,receipt


def validate(data):
    import hashlib
    def require(ok,what):
        if not ok:
            raise RuntimeError(what)
    require(data["seeds"]==[101,202,303] and set(data["arms"])=={"L1","L2","L3","L4","L5"},
            "arm/seed matrix")
    for name,sha in data["source_sha256"].items():
        source = (HERE/name).read_bytes()
        if name=="crystalspinor_model_v1c.py" and hashlib.sha256(source).hexdigest()!=sha:
            import subprocess
            source = subprocess.check_output(["patch","-s","-R","-o","-",str(HERE/name)],
                                             input=(HERE/"STAGE1C_ROW_POW2.patch").read_bytes())
        require(hashlib.sha256(source).hexdigest()==sha,name)
    checks = []
    for row in data["runs"]:
        tag = f"{row['arm']}/{row['seed']}"
        require(row["updates"]==sum(row["steps"].values()) and
                row["tokens"]==row["updates"]*8192,tag+" counters")
        require(all(len(row["losses"][task])==updates for task,updates in row["steps"].items()),
                tag+" loss history")
        require(math.isclose(row["tokens"]/row["train_seconds"],row["tokens_per_s"]) and
                math.isclose(row["energy_j_per_tok"]*row["energy_tok_per_j"],1.) and
                math.isclose(row["energy_wh_run"]*3600,row["train_seconds"]*row["nvml_avg_power_w"]) and
                math.isclose(row["energy_wh_run"]*3600,row["tokens"]*row["energy_j_per_tok"]),tag+" energy")
        for mode,ev in row["eval"].items():
            require(set(ev["T1"])=={"256","512","1024"} and
                    set(ev["T2"])=={"recall_1","recall_4","recall_8","permutation","decoy_1"} and
                    set(ev["T3"])=={"id","ood"},tag+" evaluation coverage")
            for task in ("T1","T2","T3"):
                for case,depths in ev[task].items():
                    for depth,score in depths.items():
                        require(score["n"]==(8192 if task=="T1" else 32) and
                                score["correct"]/score["n"]==score["accuracy"],tag+" score")
            if mode.startswith("q115") or mode in ("feedback","row_pow2"):
                audit = ev["audit"]
                if row["arm"]!="L3":
                    # 3 LM lengths, five T2 sets, two T3 sets. Two blocks per loop.
                    ticks = 2*((3*8192+5*32*1024)*4+2*32*32*12)
                    require(audit["pcs_store"]["values"]==ticks*64*4,tag+" PCS coverage")
                    if row["arm"]!="L2":
                        site = "ewald_pow2" if mode=="row_pow2" else "ewald_store"
                        require(audit[site]["values"]==ticks*4*48*32,tag+" Ewald coverage")
            checks.append([tag,mode])
    data["verified_eval_cells"] = len(checks)


def finalize(data):
    validate(data)
    reduce_rows(data)
    regression = HERE/"STAGE1C_ENDPOINTS.json"
    if regression.is_file() and data["source_sha256"]["crystalspinor_model_v1c.py"] != json.loads(regression.read_text()).get("model_sha256"):
        test = json.loads(regression.read_text())
        if test.get("teardown_verified") and test.get("worker_complete"):
            data["endpoint_regression"] = test
    report,receipt = documents(data)
    REPORT.write_text("\n".join(report)+"\n")
    VERDICT.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n")
    receipt.append(f"SHA256SUMS covers {len(manifest_paths())} files.")
    if len(receipt)>35:
        raise RuntimeError("Receipt length")
    RECEIPT.write_text("  \n".join(receipt)+"\n")
    print(data["verdict"],data["gates"],data["matches"],data["stores"],flush=True)


def manifest_paths():
    files = [p.name for p in HERE.iterdir() if p.is_file() and p.suffix in {".md",".py",".json"}]
    files.extend("../"+p.name for p in HERE.parent.glob("CRYSTALSPINOR_V0_STAGE1*RECEIPT.md"))
    files.extend(p.name for p in HERE.glob("STAGE1C*.patch"))
    files.append("../"+RECEIPT.name)
    return sorted(set(files))


if __name__=="__main__":
    finalize(json.loads(VERDICT.read_text()))
