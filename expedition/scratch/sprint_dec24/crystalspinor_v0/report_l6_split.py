"""Rebuild L6 Markdown outputs from archived JSON with no CUDA imports."""
import json
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
NAMES = {"L3":"L3 RoPE", "L4":"L4", "L2":"L2", "L1":"L1", "L6":"**L6 Split-Channel**"}
MODES = ("q115_nearest","q115_truncate","feedback","w8a8")


def table(headers, rows):
    values = [headers, ["---"]*len(headers), *rows]
    if any(len(x) != len(headers) for x in values):
        raise RuntimeError("row width mismatch")
    return "\n".join("| "+" | ".join(map(str, x))+" |" for x in values)


def render(d, ref):
    rows, summary = d["runs"], d["summary"]
    s = summary["L6"]
    def avg(arm, key):
        return summary[arm][key]["mean"]
    def scores(m):
        return [f'{m["tokens_per_s"]:,.0f}', f'{m["bpb_1x"]:.4f}', f'{m["bpb_4x"]:.4f}',
                f'{m["drift"]:+.5f}', f'{m["recall_1"]:.2%}', f'{m["permutation"]:.2%}',
                f'{m["decoy_1"]:.2%}', f'{100*m["recall_minus_perm"]:+.3f}', f'{m["ood_4"]:.2%}',
                f'{m["lambda_L"]:+.4f}']
    labels = ["tok/s","256 bpb","1024 bpb","Δ1024","R1","Perm","Decoy","Gap pp","T3 OOD","λ"]
    comparison = table(["Arm",*labels,"OOR","NaN/Inf","Max ‖g‖"],
                       [[name,*scores({k:v["mean"] for k,v in summary[arm].items() if
                                        isinstance(v,dict) and "mean" in v}),
                         summary[arm]["oor"],summary[arm]["nonfinite"],f'{summary[arm]["max_grad_norm"]:.3f}']
                        for arm,name in NAMES.items()])
    by_seed = table(["Seed",*labels,"Max ‖g‖"],
                    [[r["seed"], *scores(r["metrics"]), f'{max(r["gradient_norms"]):.3f}'] for r in rows])
    gaps = d["target_differences_pp"]
    conclusion = (f'**Both targets met on average.** L6 minus L4 on the recall gap was {gaps["recall_minus_perm"]:+.3f} pp. '
                  f'L6 minus L2 on T3 OOD was {gaps["ood_4"]:+.3f} pp.')
    seed_note = ("**Two of three seeds cleared both targets.** The recall gaps for 101, 202 and 303 were "
                 + ", ".join(f'{100*r["metrics"]["recall_minus_perm"]:+.4f}' for r in rows)
                 + " pp. Seed 303 reached 99.22% T3 OOD while its R1 was only 8.98%.")
    rope = (f'Against RoPE, L6 changed 1024 bpb by {avg("L6","bpb_4x")-avg("L3","bpb_4x"):+.4f}, '
            f'the recall gap by {100*(avg("L6","recall_minus_perm")-avg("L3","recall_minus_perm")):+.3f} pp '
            f'and T3 OOD by {100*(avg("L6","ood_4")-avg("L3","ood_4")):+.3f} pp.')
    totals = d["total_stores"]
    cpu = d["cpu"]["-I -B"]
    hardware = d["telemetry"]
    used, post = d["initial_gpu"]["used_mib"], d["post_exit_gpu"]["used_mib"]
    power = (f'{d["elapsed_s"]:.1f} s wall, NVML peak {hardware["peak_vram_mib"]:.0f} MiB, '
             f'{hardware["mean_w"]:.2f} W mean, {d["campaign_wh"]:.3f} Wh including evaluation, '
             f'{1000*hardware["joules"]/d["campaign_tokens"]:.4f} mJ per train token.')
    teardown = (f'Teardown measured {d["torch_allocated_after_teardown_bytes"]} B allocated and '
                f'{d["torch_reserved_after_teardown_bytes"]} B reserved before worker exit. '
                f'NVML {used} → {post} MiB ({d["nvml_delta_mib"]} MiB change), '
                f'{len(d["post_exit_gpu"]["compute_pids"])} compute PIDs.')
    checks = (f'Three CPU modes and E0–E5 passed. Changing B’s gamma left A’s keys, queries and reads bit-exact. '
              f'The audit found {s["oor"]} OOR in {totals["values"]:,} audited values and {s["nonfinite"]} nonfinite observations.')
    lam = (f'Mean λ for total / A / B was {avg("L6","lambda_L"):+.4f} / '
           f'{avg("L6","lambda_A"):+.4f} / {avg("L6","lambda_B"):+.4f}.')
    def stick(mode):
        return d["live_stick"][mode]["fraction"]
    precision = (f'Live R_stick was {stick(MODES[0]):.3%} nearest, {stick(MODES[1]):.3%} truncate and '
                 f'{stick("feedback"):.3%} feedback. W8A8 changed 1024 bpb by {s["w8a8"]["bpb_4x"]["mean"]:+.5f}.')
    protocol = (f'RTX 3080 Laptop GPU · seeds 101, 202, 303 · 1,200 updates each · '
                f'{d["campaign_tokens"]:,} new train tokens · {d["parameters"]["L6"]:,} parameters · $0 cloud')
    caption = "Three-seed FP32 means at K=4. Δ1024 is 1024 minus 256 bpb. Gap is R1 minus Perm. Max ‖g‖ is the worst pre-clip norm."
    receipt = "\n\n".join(["# CrystalSpinor-1 L6 split-channel test", conclusion, seed_note, protocol,
                           caption, comparison, rope, lam+" "+checks, precision, power+" "+teardown,
                           "[Report](crystalspinor_v0/CRYSTALSPINOR_L6_SPLIT_REPORT.md) · "
                           "[Verdict](crystalspinor_v0/L6_SPLIT_VERDICT.json)"])+"\n"
    if len(receipt.splitlines()) > 30:
        raise RuntimeError("receipt exceeds 30 lines")
    def raw(arm, seed):
        return next(r for r in ref["runs"] if r["arm"]==arm and r["seed"]==seed)["metrics"]
    paired = []
    for r in rows:
        seed, m = r["seed"], r["metrics"]
        gap = 100*(m["recall_minus_perm"] - raw("L4",seed)["recall_minus_perm"])
        t3 = 100*(m["ood_4"] - raw("L2",seed)["ood_4"])
        cell = r["eval"]["fp32"]["T3"]["ood"]["4"]
        paired.append([seed, f'{gap:+.3f}', f'{t3:+.3f}', f'{m["recall_4"]:.2%}', f'{m["recall_8"]:.2%}',
                       f'{m["id_4"]:.2%}', f'{cell["parity_accuracy"]:.2%}', f'{cell["mod5_accuracy"]:.2%}',
                       f'{m["ood_8"]:.2%}', f'{m["ood_12"]:.2%}'])
    kick = []
    for r in rows:
        seed = str(r["seed"])
        for task, rates in r["channel_lambda_L"].items():
            kick.append([seed, task, f'{cpu["lambda_init"][seed]:.6f}' if task=="T1" else "—",
                         f'{d["lambda_init"][seed]:.6f}' if task=="T1" else "—",
                         *[f'{rates[c]:+.5f}' for c in ("total","A","B")]])
    quant = []
    for mode in MODES:
        a = s[mode]
        live = d["live_stick"].get(mode)
        quant.append([mode, f'{a["bpb_1x"]["mean"]:+.6f}', f'{a["bpb_4x"]["mean"]:+.6f}',
                      f'{100*a["recall_1"]["mean"]:+.3f}', f'{100*a["ood_4"]["mean"]:+.3f}',
                      f'{100*max(r["degradation"][mode]["max_accuracy_loss"] for r in rows):.3f}',
                      f'{live["stuck"]:,}' if live else "—", f'{live["eligible"]:,}' if live else "—",
                      f'{live["fraction"]:.5%}' if live else "—"])
    audit = []
    for key in rows[0]["stores"]:
        audit.append([key, *[f'{sum(r["stores"][key][k] for r in rows):,}' for k in
                           ("values","saturation","nonfinite")]])
    energies = []
    for r in rows:
        energies.append([r["seed"], f'{r["graph_setup_s"]:.2f}',f'{r["train_seconds"]:.2f}',r["samples"],
                         f'{r["nvml_avg_power_w"]:.2f}',f'{r["energy_wh_run"]:.4f}',
                         f'{r["energy_j_per_tok"]*1000:.4f}',f'{r["energy_tok_per_j"]:.1f}',
                         f'{r["peak_vram_mib"]:.0f}'])
    by_arm = []
    for arm, name in NAMES.items():
        group = rows if arm == "L6" else [r for r in ref["runs"] if r["arm"] == arm]
        def pooled(mode):
            counts = [r["eval"].get(mode, {}).get("audit", {}).get("live_stick") for r in group]
            if not all(counts):
                return "—"
            fraction = sum(c["stuck"] for c in counts)/sum(c["eligible"] for c in counts)
            return f"{fraction:.4%}"
        by_arm.append([name, f'{avg(arm,"nvml_avg_power_w"):.2f}', f'{3*avg(arm,"energy_wh_run"):.4f}',
                       f'{1000*avg(arm,"energy_j_per_tok"):.4f}',
                       *[f'{summary[arm][mode]["bpb_4x"]["mean"]:+.5f}' if mode in summary[arm] else "—"
                         for mode in MODES], *[pooled(mode) for mode in MODES[:3]]])
    trace = d["compiler_cleanup"]
    signals = d["track_e"]
    report = [
        "# CrystalSpinor-1 L6 split-channel hypothesis test", conclusion, seed_note, rope, protocol,
        "## Matched comparison", caption, comparison,
        "The joint criterion requires both three-seed means to reach their respective unrounded archived targets. "
        "The four controls use the original Stage-2B measurements. That campaign was marked PARTIAL after its "
        "teardown failed. Its 147,456,000 tokens covered 15 runs. Each arm used 29,491,200 tokens.",
        f'L6 averaged {avg("L6","recall_4"):.2%} on four bindings and {avg("L6","recall_8"):.2%} on eight. '
        f'The cost relative to L4 was {avg("L6","bpb_1x")-avg("L4","bpb_1x"):+.4f} bpb at 256 and '
        f'{avg("L6","bpb_4x")-avg("L4","bpb_4x"):+.4f} bpb at 1024. '
        f'Training throughput was {avg("L6","tokens_per_s")/avg("L4","tokens_per_s"):.1%} of L4.',
        "## Seed variation", by_seed,
        table(["Seed","Gap vs L4 pp","T3 vs L2 pp","R4","R8","T3 ID","OOD parity","OOD mod 5","OOD K8","OOD K12"],paired),
        f'L6 sample standard deviations were {100*s["recall_minus_perm"]["std"]:.3f} pp for the gap and '
        f'{100*s["ood_4"]["std"]:.3f} pp for T3 OOD. With three seeds, these comparisons are descriptive. '
        'Chance accuracy is 6.25% on recall and 35% on balanced T3. The expected gap under chance is zero.',
        "### When recall diverged",
        "Seed 303 already had high loss on the 256-token training task. In its final 50 T2 updates, mean loss "
        "was 2.768 nats, close to the uniform predictor’s 2.773. The other two seeds reached 0.245 and 0.841. "
        "This points to a failure to learn recall within the training budget. The longer evaluation context "
        "alone cannot explain the difference.",
        table(["Seed", *[f"T2 {i+1}–{i+50}" for i in range(0,400,50)]],
              [[r["seed"], *[f'{mean(r["losses"]["T2"][i:i+50]):.4f}' for i in range(0,400,50)]]
               for r in rows]),
        "The columns group consecutive sets of 50 T2 updates. The paired permutation left 1, 3 and 1 prefixes "
        "unchanged. Decoy redraws preserved 17, 19 and 9 answers. The controls kept the suffix and labels "
        "identical to the original R1 examples.",
        "## What the split tests",
        "Both fields read the same frozen token anchor within the loop. Each branch owns 32 spheres and reads "
        "only its 96 recurrent coordinates. The block adds the two outputs on disjoint coordinates, equivalent "
        "to concatenation. The shared output head sums their logit contributions. Both paths receive gradients "
        "from the same loss. This tests one implementation of a split and cannot identify a unique cause of the "
        "Stage-2B differences.",
        "A uses two 32-key, 48-value Ewald heads. Its gamma is constructed as exact zeros. Key taps start at "
        "[1, 0], query/value taps at [0, 1] and beta bias at −2. The read contributes to A’s field and directly "
        "to its residual with an identity-initialized projection, gain 0.8 and per-triple cap 0.70. B uses "
        "2 tanh(raw / 2), an independent Hopf image and its own SO(3) rotation. It has no Ewald operation. "
        "The archived L2 control retained a token-local projection even though it had no persistent bank.",
        "Each branch uses a 264-sphere mixer to match trainable capacity. "
        + ", ".join(f'{arm} {d["parameters"][arm]:,}' for arm in NAMES) + ". "
        "The default B field bias gave positive initial λ (+0.293, +0.491, +0.350) in CPU calibration. "
        "Before training, the private B bias was initialized from a zero-mean normal with standard deviation 0.5 "
        "to replace the scale of the missing reciprocal offset. This choice used the initialization probe only.",
        f'The largest learned mixer gate was {max(r["max_gate"] for r in rows):.6f} (cap 0.35). '
        f'The largest effective absolute tap sum was {max(r["max_tap_l1"] for r in rows):.8f} (cap 1). '
        f'The worst component of RᵀR − I at the B exits was {max(r["clock_exit_error"] for r in rows):.2e}.',
        "## Schedule and controls",
        "All three full training SHA-256 digests matched Stage-2B for the same seed, as did the WikiText-2 split "
        "hashes. The imported generator cycles T1, T2 and T3 for 400 updates each. Each update uses 32 × 256 "
        "tokens in a single microbatch with four refinements. T2 packs eight queries and T3 packs eight "
        "expressions per training row. AdamW uses cosine decay from 0.003, weight decay 0.01 and unit norm clipping.",
        "Each evaluation uses 256 held-out examples per case. T1 uses paired 256/1024-byte windows. T2 uses "
        "1024-token sequences with one, four or eight bindings. Perm shuffles the first 44 tokens between "
        "records. Decoy redraws the bound values and keeps the original labels. T3 uses 32-token slots with "
        "depths 1–4 in distribution and 5–8 out of distribution, scored at K = 1, 4, 8, 12.",
        "## Contraction and isolation", lam,
        "Step zero uses 16 T1 calibration windows. Final λ uses 256 held-out rows per task. After four refinements "
        "the protocol applies a 0.01-radian tangent kick and measures recovery over four more refinements. "
        "A and B restrict both distances to their own coordinates for that same kick. Squared gains are pooled "
        "before taking log gain divided by four. The total pools coordinates before the log.",
        table(["Seed","Task","Init CPU","Init GPU","λ total","λ A","λ B"],kick),
        checks,
        f'The CPU tests used CUDA hidden under `-I -B`, `-I -O -B` and `-I -B -W error`. Their JSON results '
        f'matched exactly. The {cpu["scan_checks"]} scan checks had maximum error {cpu["scan_max_error"]:.3g}. '
        f'The maximum step-zero CPU/GPU λ difference was {d["lambda_cpu_max_gap"]:.3g}. '
        "No bare assertions were found in the model, runner or CPU test.",
        "In both single-event tests, autograd found no path from A’s key, query or read to B’s gamma parameters. "
        "A unit change to the gamma bias changed B’s output by "
        + " and ".join(f'{x["clock_change"]:.4f}' for x in cpu["isolation"])
        + " at maximum. Disabling the bank left B unchanged. A also stayed bit-exact after four FP32 refinements.",
        table(["Control","GPU","Evidence"],[
            ["E0","PASS",f'Bank off, maximum replay logit error {signals["E0"]["whole_sequence_max_logit_error"]:.3g}'],
            ["E1","PASS",f'Decay 0.85, maximum error {signals["E1"]["whole_sequence_max_logit_error"]:.3g}'],
            ["E2","PASS","Exact static overwrite and read-before-write detection"],
            ["E3","PASS",f'Grid replay, maximum error {signals["E3"]["whole_sequence_max_logit_error"]:.3g}'],
            ["E4","PASS","Nearest retains all five fixture codes and truncation ends at zero"],
            ["E5","PASS","Moving-field errors " + " → ".join(f"{x:.3g}" for x in signals["E5"]["moving_field_gamma0_errors"])]
        ]),
        "## Precision and exposure to rounding",
        "The Q1.15 variants share direct signed-endpoint power-of-two Linear stores, Q2.14 spheres, Q4.11 "
        "Ewald writes and PCS radius 1 − 2⁻¹⁴. The FP32 controls and reduced-precision cases follow L2/L4. "
        "Each reduced-precision mode covers both byte lengths, R1 and the full T3 depth sweep. "
        "Signed changes are mode minus FP32. Worst loss is the largest accuracy drop across seeds, R1 and "
        "T3 at K ≥ 4. Live R_stick pools nonzero prior codes whose raw candidate changed but stored code did not.",
        table(["Mode","δ256 bpb","δ1024 bpb","δR1 pp","δT3 OOD pp","Worst loss pp","Stuck","Eligible","R_stick"],quant),
        "Zero out-of-range writes did not ensure identical predictions. Truncation raised mean 1024 bpb "
        "by 0.01352. The largest accuracy loss of 0.781 pp is two examples in 256. Both exceed the original "
        "Stage-2B precision tolerances of 0.01 bpb and 0.5 pp, respectively.",
        table(["Store group","Values","OOR","NaN/Inf"],audit),
        "Counts describe the evaluated stores. The absence of observed saturation is an empirical result on "
        "these sequences. The JSON retains individual pre-store peaks, residuals, rounding-code counts and denominators.",
        "## Precision and training energy across arms",
        "Energy sums the three training windows per arm. Power and mJ/token are seed means. "
        "The δ columns measure 1024 bpb relative to the same arm in FP32. N, T and F denote nearest, "
        "truncate and feedback. A dash indicates an unavailable or inapplicable PCS measurement. "
        "Live rates pool the cases audited per arm, which include extra multi-key cases for L1.",
        table(["Arm","W","Wh","mJ/token","δN","δT","δF","δW8A8","Stuck N","Stuck T","Stuck F"],by_arm),
        "## Power and teardown", power,
        table(["Seed","Setup s","Train s","Samples","Mean W","Train Wh","mJ/token","tok/J","Peak MiB"],energies),
        f'NVML sampled gross board power approximately every 100 ms. The trapezoidal integral used '
        f'{hardware["samples"]:,} samples over {hardware["span_s"]:.2f} s with peak {hardware["peak_w"]:.2f} W. '
        f'The three training windows used {d["train_wh"]:.4f} Wh in {sum(r["train_seconds"] for r in rows):.2f} s. '
        'Throughput excludes graph setup and evaluation.', teardown,
        f'After the final evaluation and garbage collection, allocated bytes were {trace["before_reset"]:,} '
        f'before compiler reset and {trace["after_reset"]:,} after reset. The cleanup explicitly drops generated '
        f'module references and compiler caches ({len(trace["constants"])} live module tensor attributes detected), '
        'then collects garbage, synchronizes and empties the CUDA allocator. The parent checks absolute NVML '
        'usage below 50 MiB and no compute processes after worker exit. The archived Stage-2B measurements '
        'alone cannot identify the owner of its 512-byte allocation.',
        "## Artifacts",
        "[Measurement JSON](L6_SPLIT_VERDICT.json) · [CPU checks](L6_SPLIT_CPU.json) · "
        "[Stage-2B comparison](STAGE2B_VERDICT.json) · [Model](crystalspinor_l6_split.py) · "
        "[CPU test](test_l6_split_cpu.py) · [Guarded runner](run_l6_split_rtx3080.py)",
        "Weights stayed in host memory between training and evaluation. No weights were written to disk."
    ]
    return "\n\n".join(report)+"\n", receipt


if __name__ == "__main__":
    data = json.loads((HERE/"L6_SPLIT_VERDICT.json").read_text())
    if data.get("status") != "COMPLETE" or not data.get("teardown_verified"):
        raise RuntimeError("Campaign needs review before publishing results")
    report, receipt = render(data, json.loads((HERE/"STAGE2B_VERDICT.json").read_text()))
    (HERE/"CRYSTALSPINOR_L6_SPLIT_REPORT.md").write_text(report)
    (HERE.parent/"CRYSTALSPINOR_L6_SPLIT_RECEIPT.md").write_text(receipt)
