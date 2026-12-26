"""Validate the local diagnostic receipts. Only aggregate hashes enter Markdown."""
import csv
import hashlib
import json
import operator
from pathlib import Path

campaign = Path(__file__).parent
repo = Path("[REDACTED_SECRET:unix_home_path]/Projects/tidepool")
stage = Path("[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v20_pilot")
ids = ["P0", "Fast", "P1"] + [
    f"P2_{lr}_{beta}_{loss}" for lr in (1, 2) for beta in (95, 99) for loss in ("cos", "only")
] + ["P3_fixed", "P3_gain", "P4", "AR", "MDLM"]
controls = ids[-2:]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text())


binary = sha(repo / "tidepool")
old = read(campaign / "STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json")
manifest = old["manifest"]
tests = read(stage / "self-test.json")
assert tests["status"] == "PASS" and binary in tests["inputs"].values()
assert all(x["pass"] for x in tests["checks"])
receipts, train, fp, w4, init, exits, ledgers = {}, {}, {}, {}, {}, {}, {}


def numbers(row):
    result = {}
    for k, v in row["metrics"].items():
        try:
            result[k] = float(v)
        except ValueError:
            continue
    return result


def ingest(key):
    r = receipts[key] = read(stage / (key + ".json"))
    assert r["threads"] == 4 and r["seed"] == 23901 and r["manifest"] == manifest
    assert r["status"] == "DIAGNOSTIC" and not r["errors"] and all(x["pass"] for x in r["checks"])
    assert binary in r["inputs"].values()
    for path, digest in r["artifacts"].items():
        assert Path(path).resolve().is_relative_to(stage) and sha(path) == digest
    t, pack, q, raw, *rest = r["runs"]
    assert t["weights"] == q["weights"] == raw["weights"] == pack["weights"]
    assert t["params"] == 98688 and pack["payload"] == q["payload"] == 56832
    assert 29e9 < t["ns"] <= 30e9 and t["update"] > 0
    train[key] = numbers(t)
    train[key].update(ns=t["ns"], steps=t["update"], sites=t["sites"])
    fp[key], w4[key] = numbers(raw), numbers(q)
    if key not in controls:
        exits[key] = numbers(rest.pop(0))
        rows = [json.loads(x) for x in (stage / key / "23901/tidepool/wall/fp32/replay.jsonl").read_text().splitlines()]
        assert len(rows) == 1024
        for i, row in enumerate(rows):
            assert (row["panel"], row["index"]) == divmod(i, 512)
            assert len(row["site_labels"]) == (1 if i < 512 else 32)
            assert not row["certified_flips"] and row["bound_slack"] >= 0
            if key == "P4":
                assert len(row["site_tails"]) == len(row["site_labels"])
        for field in ("flips", "certified_flips"):
            assert sum(x[field] for x in rows) == exits[key]["panel4/" + field]
        assert sum(x["depth"] < 6 and x["window_label"] == "CERTIFIED" for x in rows) == exits[key]["panel4/certified_early"]
    if rest:
        init[key] = numbers(rest[0])
    with (stage / key / "updates.csv").open() as f:
        records = ledgers[key] = list(csv.DictReader(f))
    assert len(records) == t["update"] and int(records[-1]["ns"]) == t["ns"]
    for col, field in zip("FORP", ("forward_backward_ns", "optimizer_ns", "reduction_ns", "repack_ns")):
        assert sum(int(row[col]) for row in records) == train[key][field]
    for row in records:
        n = int(row["waves"])
        assert int(row["text_targets"]) == n * (225 if key in ("P0", "P1", "Fast", "MDLM") else 448)
        assert int(row["image_targets"]) == (24*n - 8*(n%2) if key in ("P0", "P1", "Fast", "MDLM") else 64*n)
        assert int(row["processed_sites"]) == n * (960 if key.startswith(("P2", "P3", "P4")) else 512)


def spectrum(data, holes=None):
    def values(suffix):
        return [v for k, v in data.items() if "/layer/" in k and k.endswith("/"+suffix)
                and (holes is None or k.startswith(f"panel2/{holes}/"))]
    return [op(values(k)) for k, op in (("erank",min), ("pr",min), ("corr",max),
                                        ("max_rms",max), ("max_median",max), ("centered_max_median",max))]


def summarize(key):
    f, t = fp[key], train[key]
    return key, t["steps"], t["overhead_ratio"], f["panel1/bpb"], *spectrum(f)[:2], f["panel5/random/mse"]


if __name__ == "__main__":
    for key in ids:
        if (stage / (key + ".json")).exists():
            ingest(key)
            print(*summarize(key))
    if len(receipts) < len(ids):
        raise SystemExit(0)

gates = {}


def test(gate, name, value, op, target):
    passed = {"<": operator.lt, ">": operator.gt, "<=": operator.le,
              ">=": operator.ge, "=": operator.eq}[op](value, target)
    gates.setdefault(gate, []).append(dict(name=name, lhs=value, op=op, rhs=target, passed=passed))


def delta(k):
    return w4[k]["panel1/bpb"] - fp[k]["panel1/bpb"]


def grade():
    t, f, q, x = train["P4"], fp["P4"], w4["P4"], exits["P4"]
    rate = t["sites_per_second"]
    test("G1", "input sites/s", rate, ">=", 2000)
    test("G1", "rate / faster control", rate/max(train[k]["sites_per_second"] for k in controls), ">=", .2)
    test("G1", "steps", t["steps"], ">=", 256)
    test("G1", "overhead / F", t["overhead_ratio"], "<", .15)
    test("G1", "overhead ms", t["overhead_ratio"]*t["forward_backward_ns"]/t["steps"]/1e6, "<", 1.97)
    test("G2", "BPB vs control", f["panel1/bpb"], "<=", min(fp[k]["panel1/bpb"] for k in controls)+.25)
    test("G2", "BPB vs unigram", f["panel1/bpb"], "<=", f["panel1/unigram_bpb"]-.1)
    for n in [16, 32]:
        key = f"panel2/{n}/accuracy"
        test("G2", f"{n} accuracy floor", f[key], ">=", .20)
        test("G2", f"{n} accuracy vs control", f[key], ">=", max(fp[k][key] for k in controls)-.03)
    test("G2", "live distinct-2", f["panel3/distinct2"], ">=", .9*min(fp[k]["panel3/distinct2"] for k in controls))
    test("G2", "invalid UTF-8", f["panel3/invalid_utf8"], "<=", max(fp[k]["panel3/invalid_utf8"] for k in controls)+.02)
    test("G2", "unresolved", f["unresolved_slots"], "=", 0)
    for point, bank in [("init", init), ("wall", fp)]:
        for n in [16, 32]:
            rank, pr, corr, rms, med, cen = spectrum(bank["P4"], n)
            p = f"{point} {n} "
            test("G3", p+"effective rank", rank, ">=", 8)
            test("G3", p+"PR", pr, ">=", 8)
            test("G3", p+"correlation", corr, "<=", .995)
            test("G3", p+"peak/RMS", rms, "<=", 9.0001)
            test("G3", p+"max/median", med, "<=", min(9.0001, 1+min(spectrum(bank[k], n)[4] for k in controls)))
            test("G3", p+"centered max/median", cen, "<", 20)
    test("G3", "max training ratio", t["training_max_act_ratio"], "<=", 9.0001)
    test("G4", "all payload and parity checks", len(receipts), "=", len(ids))
    test("G4", "KL nats", q["panel1/w4_kl"], "<=", .03)
    test("G4", "KL vs control", q["panel1/w4_kl"], "<=", .003+min(w4[k]["panel1/w4_kl"] for k in controls))
    test("G4", "positive BPB loss", max(0,delta("P4")), "<=", .05)
    test("G4", "BPB loss vs control", max(0,delta("P4")), "<=", .01+min(max(0,delta(k)) for k in controls))
    for n in [16,32]:
        key = f"panel2/{n}/accuracy"
        test("G4", f"{n} accuracy loss", f[key]-q[key], "<=", .01)
    test("G4", "distinct-2", q["panel3/distinct2"], ">=", .95*f["panel3/distinct2"])
    test("G4", "live accuracy loss", f["panel3/accuracy"]-q["panel3/accuracy"], "<=", .02)
    test("G4", "unresolved", q["unresolved_slots"], "=", 0)
    easy, hard = x["panel4/0/depth"], x["panel4/1/depth"]
    test("G5", "easy depth", easy, "<=", 3.6)
    test("G5", "depth difference", hard-easy, ">=", .5)
    test("G5", "savings", 1-(easy+hard)/12, ">=", .25)
    for k, op, limit in [("scan2_easy",">=",128),("early",">",0),("certified_fraction",">=",.5),
                         ("certified_scan2_easy",">=",64),("certified_accuracy",">=",.5),
                         ("certified_flips","=",0),("bound_violations","=",0),("site_bound_violations","=",0),
                         ("throughput_ratio",">=",1.1)]:
        test("G5", k, x["panel4/"+k], op, limit)
    for n in [0,1]:
        for subset in ["","early_"]:
            for stat, limit in [("accuracy_loss",.01), ("ce_increase",.05)]:
                name = f"{n}/{subset}{stat}"
                test("G5", name, x["panel4/"+name], "<=", limit)
    for k in ["total_scans","dense_flops","solve_flops"]:
        test("G5", k, x["panel4/"+("" if k=="total_scans" else "adaptive_")+k], "=", x["panel4/reversed_"+k])
    test("G5", "adaptive vs reverse CE", x["panel4/adaptive_ce"], "<=", x["panel4/reversed_ce"]-.005)
    test("G6", "byte errors", next(c["value"] for c in tests["checks"] if c["name"]=="bent.roundtrip"), "=", 0)
    test("G6", "clean MSE", f["panel5/clean_mse"], "<=", 1e-12)
    v = f["panel5/random/mse"]
    test("G6", "MSE vs clean", v, "<=", f["panel5/clean_mse"]+.04)
    test("G6", "MSE vs null", v, "<=", .98*min(f["panel5/random/null_nearest"],f["panel5/random/null_zero"]))
    test("G6", "MSE vs control", v, "<=", .01+min(fp[k]["panel5/random/mse"] for k in controls))
    for k in ["flagged","observed_changes"]:
        test("G6", k, sum(f["panel5/"+p+"/"+k] for p in ["random","central"]), "=", 0)
    test("G6", "modality replay", f["panel5/modality_replay"], "=", 1)


def verdict(g):
    return "PASS" if all(c["passed"] for c in gates[g]) else "FAIL"


def common_updates():
    n = min(len(ledgers[k]) for k in ["P0","Fast"])
    for i in range(n):
        for col in ["loss","erank","ratio","text_targets","image_targets","waves","processed_sites"]:
            assert ledgers["P0"][i][col] == ledgers["Fast"][i][col]
    return n


def table(headers, rows):
    return "\n".join(["| "+" | ".join(headers)+" |","|"+"---|"*len(headers)] +
                     ["| "+" | ".join(map(str, row))+" |" for row in rows])


def fmt(*values):
    return [f"{v:.8f}" for v in values]


def training_row(k):
    t = train[k]
    ms = [t[field]/t["steps"]/1e6 for field in ("forward_backward_ns","optimizer_ns","reduction_ns","repack_ns")]
    return [k,t["steps"],int(t["wave"]),f'{t["ns"]/1e9:.9f}',f'{t["sites_per_second"]:.2f}',
            f'{t["processed_sites"]*1e9/t["ns"]:.2f}',*[f"{x:.5f}" for x in ms],f"{sum(ms[1:]):.5f}",f'{100*t["overhead_ratio"]:.4f}%']


def quality_row(k):
    f = fp[k]
    return [k,*fmt(f["panel1/bpb"],f["panel2/16/ce"],f["panel2/16/accuracy"],f["panel2/32/ce"],
                   f["panel2/32/accuracy"], f["panel3/distinct2"],f["panel3/invalid_utf8"],
                   f["panel5/random/mse"],f["panel5/central/mse"])]


def replay_row(k,x):
    return [k,*fmt(x["panel4/0/depth"],x["panel4/1/depth"]),
            *[int(x["panel4/"+s]) for s in ["scan2_easy","early","certified_scan2_easy","certified_early"]],
            *fmt(x["panel4/certified_fraction"]),fmt(x["panel4/certified_accuracy"])[0] if x["panel4/certified_early"] else "NA",
            *[int(x["panel4/"+s]) for s in ["certified_sites","flips","certified_flips","site_bound_violations"]]]


def additional_checks():
    other = {k: read(stage/(k+".json")) for k in ["simd-check","scalar-check","P4_legacy_cert"]}
    for k, r in other.items():
        assert binary in r["inputs"].values() and all(x["pass"] for x in r["checks"])
        assert r["status"] in ("PASS","DIAGNOSTIC")
        for path, digest in r["artifacts"].items():
            assert sha(path) == digest
    legacy = other["P4_legacy_cert"]["runs"][0]
    assert legacy["weights"] == receipts["P4"]["runs"][0]["weights"]
    lx = numbers(legacy)
    for k in ["flips","total_scans","adaptive_ce","reversed_ce"]:
        assert lx["panel4/"+k] == exits["P4"]["panel4/"+k]
    prefix = [line.split() for line in (stage/"prefix.log").read_text().splitlines()]
    expected = [receipts[k]["runs"][0] for k in ["P0","Fast"]]
    expected += [next(x for x in old["runs"] if x["arm"]=="tidepool" and x["update"]==2385)]
    for x in expected:
        assert [str(x["update"]),x["weights"],x["stream"]] in prefix
    return other, prefix, lx


def build():
    grade()
    common = common_updates()
    other, prefix, lx = additional_checks()
    result = {
        "schema":"lpi239.tidepool.v20.pilot", "status":"DIAGNOSTIC", "seed":23901, "threads":4,
        "binary_sha256":binary, "manifest":manifest, "prefix_replay":prefix, "common_updates":common,
        "checks_v2":tests, "supplemental":other, "arms":receipts, "pilot_clauses":gates,
        "pilot_verdict":{g: verdict(g) for g in gates},
        "file_hashes": {str(p):sha(p) for p in [
            *(stage/(k+".json") for k in ids+list(other)+["self-test"]),
            stage/"prefix.log",repo/"Makefile",repo/"run_v20.sh",
            *sorted((repo/"src").glob("*.*")),campaign/"verify_tidepool_v20.sh",
            campaign/"STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json"]}}
    dest = stage / "STAGE3B_TIDEPOOL_RECEIPT_S23901_V20_PILOT.json"
    dest.write_text(json.dumps(result,indent=1,sort_keys=True,allow_nan=False)+"\n")
    digest = sha(dest)
    print(digest, result["pilot_verdict"])
    x = exits["P4"]
    t, f, q = train["P4"], fp["P4"], w4["P4"]
    bench = numbers(tests["runs"][0])
    init_rows = [[k,h,*fmt(*spectrum(init[k],h))] for k in ["P0","P1","P4","AR","MDLM"] for h in [16,32]]
    wall_rows = [[k,*fmt(*spectrum(fp[k]),train[k]["training_max_act_ratio"])] for k in ids]
    wrows = []
    for k in ids:
        v,w = fp[k],w4[k]
        wrows.append([k,*fmt(w["panel1/bpb"],delta(k),w["panel1/w4_kl"],
                             v["panel2/16/accuracy"]-w["panel2/16/accuracy"],
                             v["panel2/32/accuracy"]-w["panel2/32/accuracy"],
                             w["panel3/distinct2"],v["panel3/accuracy"]-w["panel3/accuracy"])])
    failed = [g for g in gates if verdict(g)=="FAIL"]
    assert failed
    conclusion = "NO-GO"
    gate_rows = [[g,verdict(g),sum(c["passed"] for c in rows),len(rows),
                  ", ".join(c["name"] for c in rows if not c["passed"]) or "None"] for g,rows in gates.items()]
    p2 = [k for k in ids if k.startswith("P2")]
    best = min(p2,key=lambda k:fp[k]["panel1/bpb"])
    null = min(f["panel5/random/null_zero"], f["panel5/random/null_nearest"])
    contrast_pairs = [("P0","Fast"),("Fast","P1"),("P1","P2_1_95_cos")]
    contrast_pairs += [(k,k.replace("_cos","_only")) for k in p2 if k.endswith("cos")]
    contrast_pairs += [("P2_1_95_only","P3_fixed"),("P3_fixed","P3_gain"),("P3_fixed","P4")]
    contrasts = [[a,b,*[f"{fp[b][m]-fp[a][m]:+.7f}" for m in
                   ["panel1/bpb","panel2/16/ce","panel2/16/accuracy","panel5/random/mse"]],
                   f"{train[b]['steps']-train[a]['steps']:+d}"] for a,b in contrast_pairs]
    report = f"""# LPI-239 | Tidepool v2.0 controlled pilot

**{conclusion} for the locked 220 s per arm benchmark.** P4 failed {", ".join(failed)} at the diagnostic wall snapshot. The pilot used one seed and one sequential run per configuration. The decision below uses the numerical wall checks only. Full Stage 3 requires equal compute, longer charged clocks, frozen selection and the remaining contract evidence.

## P4 decision

{table(["Gate","Pilot","Passed","Tested","Failed checks"],gate_rows)}

P4 measured {t['sites_per_second']:.2f} input sites/s, {100*t['overhead_ratio']:.3f}% overhead, {f['panel1/bpb']:.6f} conditional BPB and {f['panel2/16/accuracy']:.4%} 16-hole accuracy. AR measured {fp['AR']['panel1/bpb']:.6f} BPB. The best observed P2 BPB was {fp[best]['panel1/bpb']:.6f} ({best}). P3 and P4 used the preselected 1×, 0.95, CE-only setting throughout. The observed P2 minimum is descriptive.

P4 trailed AR by {f['panel1/bpb']-fp['AR']['panel1/bpb']:.6f} BPB and improved on MDLM by {fp['MDLM']['panel1/bpb']-f['panel1/bpb']:.6f} BPB. Its 16-hole and 32-hole accuracies passed the absolute floors but missed the AR-relative thresholds. Live invalid UTF-8 reached {f['panel3/invalid_utf8']:.2%}. G4 failed only the relative KL test. P4 measured {q['panel1/w4_kl']:.8f} nats, above MDLM plus 0.003 ({w4['MDLM']['panel1/w4_kl']+.003:.8f}). Native W4 arithmetic parity was exact.

Only {int(x['panel4/certified_early'])} of {int(x['panel4/early'])} early windows were certified, versus a minimum of 512. The sharp rule changed coverage from {int(lx['panel4/certified_early'])} to {int(x['panel4/certified_early'])} on the same weights. Easy and hard mean depth differed by only {x['panel4/1/depth']-x['panel4/0/depth']:.5f} scans. The anchor reduced random MSE relative to P3 fixed but still missed the nearest baseline by {f['panel5/random/mse']-null:.7f}. Zero observed drift and zero certified flips are separate safety checks.

Keep the fast path and signed lift for further diagnostic runs. Before allocating 220 seconds per arm, prioritize conditional byte quality, scan-2 coverage and a residual that improves on nearest-only interpolation. Compare the residual against a zero residual on identical masks and freeze all choices on training-only data before a new locked comparison.

## What changed and how to read the rows

- P0 runs with all upgrades off. Fast isolates G1. P1 adds the broadcast scaling and signed lift in both encoders and all six shared scans. Minimum effective rank rose from {spectrum(fp['P0'])[0]:.5f} to {spectrum(fp['P1'])[0]:.5f}. P1 still missed the participation floor at {spectrum(fp['P1'])[1]:.5f}.
- P2 adds complementary supervision. IDs give multiplier, beta2 hundredths and loss. The cos rows use CE plus 0.25 cosine. The only rows use CE. The original hidden set and its complement each contribute their hidden fraction to the canvas loss. Each site is a target exactly once. The fully masked text canvas has no second pass. This costs 15 forward/backward canvases per wave instead of eight. The original partial-noise schedule remains in place. Text exposure and the number of distinct input sites per wave remain unchanged.
- P3 changes byte encoding and readout to the two signed Walsh bases. P3_gain alone uses 16 times the squashed final proposal norm, with its gradient. The fixed and gain BPBs are {fp['P3_fixed']['panel1/bpb']:.6f} and {fp['P3_gain']['panel1/bpb']:.6f}. A zero proposal permits uniform logits. The 16 bound applies to the state at fixed gain. No positive future gain is guaranteed, so early confidence certificates fail closed.
- P4 uses --v2 --ce-only, including fixed gain, per-site certification and the anchor. A frozen P4 replay disables only the new certificate. The anchor uses minimum raster index for Manhattan ties. The bounded residual is (circle cosine minus nearest value) / 8, followed by clipping after addition to the nearest value. Its initial residual is zero up to FP32 rounding. The gain of 1/8 was an implementation choice. P3 to P4 changes both the anchor and certificate cost. Wall comparisons also change update count.
- AR and MDLM retain the v1.1 selected 4× and 0.999 AdamW settings. Same audited R3 input hashes, seed 23901, four OpenMP workers pinned to physical cores 0 through 3. Every executable ran through host_resource_guard.py with 12 GiB minimum memory and a 600 s timeout. The compiled model and benchmark use C++20, OpenMP, pthreads and AVX-512. GCC 16.2.1 used -O3 -march=native -mavx512f -fno-fast-math -ffp-contract=off -Wall -Wextra. No build warnings.

## G1 | Charged training

Each row uses the last complete update within 30 s, including update diagnostics, batching and sparse snapshot work. After an overrun the last in-budget weights are restored by deterministic replay. Receipt output, CSV formatting and evaluation are outside the clock. F excludes the union of repack intervals. O, R and P are optimizer, reduction and repack. Times are mean ms per update. Input counts each original canvas once. Processed includes complementary passes. The ledger's FLOPs and logical traffic are estimates, with incomplete charging of new operations. No compute match or hardware-counter claim follows.

{table(["Arm","Updates","Waves","Seconds","Input/s","Processed/s","F","O","R","P","O+R+P","Overhead/F"],[training_row(k) for k in ids])}

The engineering control preserves losses, rank, activation ratios and exposures for all {common} common updates. Independent fast replay matched the P0 and Fast wall weight and stream hashes at their respective updates and the published v1.1 compute snapshot at update 2385. Fast uses one additional packed transpose view per gradient call, shared by all examples and scans. The optimizer applies AVX-512 two-sided pair products, tangent projections and retractions with scalar ordered reductions and inverse-root residual checks. The eight gradient lanes still accumulate in ascending order.

{table(["Arm","Text targets","Image targets","Input sites","Processed sites"],[[k,*[int(train[k][a]) for a in ["text_targets","image_targets","sites","processed_sites"]]] for k in ids])}

## G2 and G6 | Held-out wall metrics

Conditional BPB covers 128 windows times eight teacher-forced suffix bytes. The unigram is {f['panel1/unigram_bpb']:.8f} BPB. CE is bits per hidden byte. Both hole panels use 512 windows. AR fills causally. Masked models see available context. Live scores cover 128 suffix samples. Visual metrics pool 4096 hidden pixels per mask type from 256 patches.

{table(["Arm","BPB","CE16","Acc16","CE32","Acc32","Distinct-2","Invalid UTF-8","Random MSE","Central MSE"],[quality_row(k) for k in ids])}

Random nulls were {f['panel5/random/null_zero']:.10f} (zero) and {null:.10f} (nearest). The 0.98 cutoff was {null*.98:.10f}. P4 changed MSE by {(f['panel5/random/mse']/null-1)*100:+.3f}% relative to nearest. The central nearest MSE was {f['panel5/central/null_nearest']:.10f}. P4 random and central PSNR were {f['panel5/random/psnr']:.5f} and {f['panel5/central/psnr']:.5f} dB. Clean MSE was {f['panel5/clean_mse']:.9g}. Flagged pixels and observed changes are counted in the clause table. Modality replay checks the FP32 weight hashes and conditional logits before and after image scoring.

### Wall differences

Each entry subtracts the first arm from the second. These are single-seed budget comparisons. The change in updates quantifies one source of confounding. No statistical significance is implied.

{table(["From","To","BPB","CE16","Acc16","Random MSE","Updates"],contrasts)}

## G3 | Pooled controller inputs

Each panel pools all 32,768 sites per layer. Minima and maxima are independent across layers. PR is the binding participation ratio. The pilot also checks effective rank at least 8, with over 20 as a stretch target. P0 and Fast share initialization. P1 and P2 share initial hidden features. P3 and P4 share the same text features at initialization.

{table(["Init","Holes","Min erank","Min PR","Max abs corr","Peak/RMS","Max/median","Centered max/median"],init_rows)}

{table(["Wall, both panels","Min erank","Min PR","Max abs corr","Peak/RMS","Max/median","Centered max/median","Train max ratio"],wall_rows)}

## G4 | Native W4 G32

All {len(ids)} wall models had 98,688 trainable scalars, 98,304 quantized and 384 preserved. Each packed payload contains 3,072 groups of 32 nibbles with FP16 scales plus 384 FP32 scalars, exactly 56,832 B. All scalar and SIMD expansions matched bitwise. Native and expanded losses also matched on eight mixed fixtures per model. Delta BPB is W4 minus FP32. Accuracy loss is FP32 minus W4. KL is FP32 to W4 in nats.

{table(["Arm","W4 BPB","Delta BPB","KL","Acc16 loss","Acc32 loss","W4 distinct-2","Live acc loss"],wrows)}

## G5 | Endpoint replay

Each Tidepool row uses 512 easy and 512 hard windows. Early means exit before scan six. Coverage is certified early windows divided by early windows. Accuracy averages hidden accuracy over certified early windows. NA marks an empty denominator. Certified site counts include full-depth sites. Total flips compare exit and scan six across all 16,896 hidden sites. P4 legacy uses identical weights and inputs with the global 32 R rule. The original latch remains unchanged. The sharp rule checks all nonredundant competitors, rounds tie distances down and site tails up, and includes shell and FP margins. The fixed-gain pair constant is 16 times the codeword distance. For the bent frame, the four distinct values are 8 sqrt(7), 16 sqrt(2), 24 and 32. Beating both signs of another character makes the antipodal test redundant. The tail applies the site Q and adds 2^-18 at each remaining step, then includes the 1 + 2^-17 comparison margin.

{table(["Arm","Easy depth","Hard depth","Easy at 2","Early","Cert easy at 2","Cert early","Coverage","Cert acc","Cert sites","Flips","Cert flips","Tail violations"],[replay_row(k,exits[k]) for k in ids[:-2]]+[replay_row("P4 legacy",lx)])}

P4 full/adaptive median seconds were {x['panel4/full_median_sec']:.6f}/{x['panel4/adaptive_median_sec']:.6f} over seven alternating pairs after warm-up. Speed ratio was {x['panel4/throughput_ratio']:.5f}. Adaptive and reversed mean CE were {x['panel4/adaptive_ce']:.8f} and {x['panel4/reversed_ce']:.8f} at {int(x['panel4/total_scans'])} scans each.

{table(["Fixed depth","CE","Accuracy","Seconds"],[[n,*fmt(*[x[f"panel4/fixed/{n}/"+a] for a in ["ce","accuracy","seconds"]])] for n in range(2,7)])}

## Build verification and provenance

The v2 test passed {len(tests['checks'])} checks. Additional scalar and SIMD suites passed {len(other['scalar-check']['checks'])} and {len(other['simd-check']['checks'])}. The eight-update unmodified-source fixture supplied golden gradient and weight hashes. Fast and default matched gradient, loss, weight and optimizer state every step. Each v2 finite-difference test checked 384 directions at two step sizes.

All 32,640 unordered pairs and all 256 round trips passed. Zero column sums and the exact Gram matrix 4 I establish raw and centered rank 64, condition number 1. Peak/RMS is 1, maximum off-diagonal inner product 1/8, minimum chord sqrt(7/4), and minimum correct-code gap 14 nats. The checks covered all 64 basis vectors and 1,024 random sphere inputs. FP64 batched logits matched direct dot products exactly. FP32 matched the same-order scalar transform exactly. Its maximum direct logit error was {16*next(c['value'] for c in tests['checks'] if c['name']=='fwht.fp32_direct_unit_scores'):.9g}. Maximum FP32 error against direct unit scores was {next(x['value'] for x in tests['checks'] if x['name']=='fwht.fp32_direct_unit_scores'):.9g}.

The FP32 16-site hot kernel took {bench['fwht_ns_16']:.4f} ns versus {bench['rs_gather_ns_16']:.4f} ns for an explicit 1,024-gather RS comparator ({bench['rs_gather_ns_16']/bench['fwht_ns_16']:.2f}×). These are medians of seven 4,096-call loops on prearranged inputs. The original readout uses scalar coordinate loads. The comparator models a vectorized gather implementation. FWHT uses 768 butterfly operations plus 128 scalings and XOR sign changes. The production loss batches eight FP64 lanes and inference uses the scalar FP64 transform. This microbenchmark excludes transposition, CE and backward work.

- Binary SHA-256 `{binary}`
- Pilot JSON SHA-256 `{digest}`
- R3 manifest SHA-256 `{manifest}`
- JSON and all linked checkpoints, update logs and traces reside in `{stage}`. The aggregate file is `{dest.name}`. Source and launcher hashes, per-arm argv and exact metrics are embedded. The input audit verifies the frozen files and split. Upstream rights and provenance remain subject to the original dataset caveat.
- The workspace had no Git metadata. A no-index comparison against the saved public source replaces a repository diff. No new weight payloads were written in either project.

## P4 numerical clauses

Only wall and initialization evidence is graded here. Panel 0 is easy and panel 1 is hard for G5. Full precision is retained in JSON.

{table(["Gate","Clause","Measured","Op","Limit","Result"],[[g,c["name"],f"{c['lhs']:.10g}",c["op"],f"{c['rhs']:.10g}","PASS" if c['passed'] else "FAIL"] for g,rows in gates.items() for c in rows])}
"""
    receipt = f"""# LPI-239 | Tidepool v2.0 pilot
{conclusion} for 220 s per arm. Diagnostic wall checks only, seed 23901, four threads, 30 s cap, {len(ids)} arms.
{" | ".join(g+" "+verdict(g) for g in gates)}
P4 input/s {t['sites_per_second']:.2f}, overhead {t['overhead_ratio']:.3%}, min erank {spectrum(f)[0]:.5f}, min PR {spectrum(f)[1]:.5f}.
P4 BPB {f['panel1/bpb']:.7f}, CE16 {f['panel2/16/ce']:.7f}, acc16 {f['panel2/16/accuracy']:.7f}, W4 delta {delta('P4'):+.7f}.
Certified early {int(x['panel4/certified_early'])}/{int(x['panel4/early'])}, certified flips {int(x['panel4/certified_flips'])}, random MSE {f['panel5/random/mse']:.9f}, cutoff {null*.98:.9f}.
Self-test {len(tests['checks'])}/{len(tests['checks'])}, W4 parity {len(ids)}/{len(ids)}, 98,688 scalars, 56,832 B, WEIGHTS=0.
Binary SHA-256 `{binary}`
JSON SHA-256 `{digest}`
`{dest}`
"""
    for k in ids:
        assert abs(train[k]["overhead_ratio"]*train[k]["forward_backward_ns"] - sum(train[k][i] for i in ("reduction_ns","repack_ns","optimizer_ns"))) < .001
    assert all(line.count("|")>1 for line in report.splitlines() if line.startswith("|"))
    assert len(receipt.splitlines()) <= 10 and chr(8212) not in report+receipt
    (campaign/"REPORT_W21_LPI239_TIDEPOOL_V20_PILOT.md").write_text(report)
    (campaign/"RECEIPT_TIDEPOOL_V20_PILOT.md").write_text(receipt)


if __name__ == "__main__":
    build()
