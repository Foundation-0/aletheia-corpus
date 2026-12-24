"""Regenerate the Markdown report from three-mode output and the archived trace."""
import hashlib
import json
from pathlib import Path
from statistics import fmean,median

root = Path(__file__).resolve().parent
d = json.loads((root/"replay_v3.json").read_bytes())
raw = (root/"r4_v3.json").read_bytes()
v = json.loads(raw)
h = hashlib.sha256(raw).hexdigest()
q,p,rt = v["q"],v["perf"],v["real"]
s = d["samples"]
out = []
add = out.append
batches = ("1","8","32")


def table(header,rows):
    add("|"+"|".join(header)+"|")
    add("|"+"|".join(["---"]+["---:"]*(len(header)-1))+"|")
    for row in rows:
        add("|"+"|".join(map(str,row))+"|")
    add("")


def line(b,a):
    x = p[b][a]
    return [b,a,x["n"],x["cool"],f'{x["ms"]:.6f}',f'{x["ev"]:.6f}',f'{x["watts"]:.4f}',
            f'{x["j"]:.8f}',f'{x["edp"]:.9g}',f'{x["read_ns"]:.2f}',f'{100*x["tax"]:.5f}',
            f'{x["speed"]:.4f}',f'{x["edp_gain"]:.4f}']


def pareto(key):
    x = q[key]
    k = int(key.split("/")[0])
    return [key,f"{100*(64-k)/64:.4f}",f'{x["ppl"]["active"]:.6f}',f'{x["kl"]["active"]:.6f}',
            f'{x["ppl"]["first"]:.6f}',f'{x["kl"]["first"]:.6f}',
            *[f'{rt[b][key]["speed"]:.5f}' for b in batches]]


def triple(fn):
    return " / ".join(fn(b) for b in batches)


def relative(a,b):
    return 100*(a/b-1)


def drop(b,a,c):
    return -relative(p[b][c]["ms"],p[b][a]["ms"])


def optimal(b,k):
    a = q[k]["ppl"]["active"]
    ms = rt[b][k]["ms"]
    return not any(x["ppl"]["active"]<=a and rt[b][kk]["ms"]<=ms
                   and (x["ppl"]["active"]<a or rt[b][kk]["ms"]<ms)
                   for kk,x in q.items())


a,c,f = [q[k]["ppl"]["active"] for k in ("14/8","10/4","64/8")]
gates = v["gates_1_to_3"]
header = ["K/R","Skipped %","PPL","KL","Null 1 PPL","Null 1 KL","× B1","× B8","× B32"]
add(f"""# LPI-325c · One guarded RTX 3080 Laptop GPU pass

**Overall FAIL.** The synthetic stack cleared the latency and energy gate. Qwen quality collapsed even at full ternary coverage. At K=14, R=8 the router lost to all 100 random masks on both metrics. No tested budget achieved the joint quality and 3× speed target on the 196 Qwen projections.

|Locked gate|Verdict|Evidence|
|---|---|---|
|KG-325c-1 · anti-null|{gates[0]}|PPL {a:,.3f} against {q["14/8"]["ppl"]["null"]:,.3f} mean null and {f:,.3f} Full. Dense FP16 gave {v["dense"]:.6f}.|
|KG-325c-2 · wall and EDP|{gates[1]}|Worst Fixed or Adaptive wall gain {min(p[b][arm]["speed"] for b in batches for arm in ("Fixed","MCP")):.4f}× and EDP gain {min(p[b][arm]["edp_gain"] for b in batches for arm in ("Fixed","MCP")):.4f}×. See the separate numerical miss below.|
|KG-325c-3 · graceful degradation|{gates[2]}|{len(v["cycle"])} transitions in the synthetic stress cycle, limit 2. Cool PPL changed by {relative(c,a):+.4f}%, limit +10%.|
|KG-325c-4 · safety and replay|PASS|{len(v["detected"])}/{len(v["detected"])} planted faults caught, three identical modes, {d["allocated_exit"]} B at exit and {d["post_exit_mib"]} MiB after exit.|

**Part A numerical condition FAIL.** Worst isolated Triton relative L2 was {v["local_max"]:.9g}. Against an independent, unrounded FP32 chain, {v["chain_failed"]}/480 Triton layer outputs reached or exceeded 0.001. Peak error was {v["chain_max"]:.9g}. The native single-MMA change therefore only partially satisfies the requested repair. The gate 2 verdict uses its preregistered timing and EDP conditions.

## Held-out language quality

The cached base checkpoint Qwen/Qwen2.5-1.5B at `{d["corpus"]["model"]}` was converted from BF16 storage to FP16. All 28 layers contributed Q, K, V, O, gate, up and down. These 196 matrices contain 1,310,195,712 of 1,543,714,304 unique parameters (84.87294%). The tied embedding and vocabulary head, biases and RMSNorm scales stayed dense. This tests post-training quantization of a dense model.

Salesforce/wikitext `wikitext-2-raw-v1` at `{d["corpus"]["wiki"]}` supplied the first 2,048 train inputs and 1,024 test targets. The tokenizer reads double-newline-joined rows with no extra special tokens. Each 256-token causal window resets attention and positions. Every input predicts the next token, including the last input in each window. No 256-token sequence overlaps. These are prefix estimates on four test contexts. They do not estimate uncertainty over a full corpus. The replay stores exact token IDs, dataset blob IDs, per-matrix hashes, gains and per-chunk scores.

The dense forward used grouped-query causal SDPA, Qwen rotary embeddings, RMSNorm, SwiGLU and the tied head. Train-only RMS sorts columns into 64 equal contiguous groups in the reordered input. A single scale per matrix uses five alternating threshold and mean updates. Four 2-bit planes per byte encode −1, 0, +1 as 0, 1, 2. Every packed matrix passed an exact round trip. A randomized rank-16 SVD of the RMS-weighted residual uses eight oversampling vectors and two power iterations. Undoing the RMS scaling gives U, with singular values absorbed into V. R=4 and R=8 use leading columns. The gain is gamma times the square root of the train-second-moment-weighted mean squared ternary column norm per strip. Top K uses that gain times the input norm independently for each token.

Quality inference decoded the packed matrices, applied the input masks and used FP32 accumulation with FP16 outputs. The separate timing path reads the packed bytes directly. KL is D_KL(Dense ‖ candidate) in nats per target over all 151,936 logits. PPL is exp(mean target NLL). The dense reference gave {v["dense"]:.8f} PPL and zero self-KL. Full 64/8 gave {f:.8f} PPL and {q["64/8"]["kl"]["active"]:.8f} KL. Its active and shuffled masks give identical scores.

### Paired-budget randomization tests

Each draw independently ranks the 64 strips by uniform random scores per token and projection. Seed = 325000000 + 1000 × draw + 7 × layer + projection. Draw 1 is shared across K. Normal and cool are tested separately, so the cool-fraction difference within each comparison is zero. Null summaries average individual PPLs and KLs. Reduction is 100 × (1 − active / null mean).

""")
table(["K/R","Metric","Active","Null mean","Null min","Null max","Reduction %","Wins","p","Holm p"],
      ([key,m.upper(),*[f'{x[t]:.8f}' for t in ("active","null","lo","hi")],f'{100*x["gain"]:.5f}',f'{x["wins"]}/100',x["p"],x["holm"]]
       for key in ("14/8","10/4") for m in ("ppl","kl") for x in [q[key][m]]))
add(f"""The exact one-sided rank among the observed route and 100 sampled permutations is (1 + number of nulls no worse) / 101, counting ties against Active. This is a finite randomization test over the sampled orderings. Holm covers the PPL and KL endpoints within a budget. Even 100 wins would give 1/101 raw and at least 2/101 adjusted for the smaller p, above the locked 0.01. The observed p-values are 1 under either convention. Normal missed both reductions (30% and 50%) and the Full guard (+{relative(a,f):.5f}% PPL, KL above 0.15). Cool missed its 30% reduction.

## Real projection frontier

The same dense test activations feed every timed budget, with a separate real input for each matrix. One CUDA graph replays 196 independent linear projections, excluding bias, nonlinearities, attention and the head. Dense uses FP16 cuBLAS. The active path includes channel permutation, scoring, sorting, residual projection and a packed Triton GEMV per token with a token-specific mask. A common batch-wide mask would change the operator. There are 24 channels per hidden strip and 140 per intermediate strip. The measured ratios describe the projection workload only. Quality runs the full causal model and propagates all perturbations.

Wall includes graph replay and synchronization. After a 2.05 s dense warm-up per batch, there were 16 dense observations, one untimed priming replay at each K and eight timed replays per requested point (three at other integer K). Rank-8 K order was seeded and shuffled. No per-step A/B claim is made for these separate Dense and routed shape timings. Each of the 196 operators at each B and R was compared at K=14 against the decoded operator on matched inputs. Worst relative L2 was {max(x[3] for x in d["real_checks"]):.9g} over {len(d["real_checks"]):,} comparisons.

**K∗ does not exist on this measured domain.** At R=8 the first K strictly below 1.05 × Full ({1.05*f:.6f} PPL) is 26. The complete qualifying set is 26–48, 50–51, 54–56 and 64. No K falls below 1.05 × Dense ({1.05*v["dense"]:.6f}). No K reaches 3× at any batch. Both alternative ranks also miss. The lowest R=8 PPL is {q["40/8"]["ppl"]["active"]:.6f} at K=40, still {q["40/8"]["ppl"]["active"]/v["dense"]:.2f}× Dense. The fastest measured gains, all at K=1, are {triple(lambda b:format(rt[b]["1/8"]["speed"],".5f"))}× for B=1 / 8 / 32. This nonmonotone curve rules out inferring a single threshold from just two points.

The skipped percentage counts omitted input strips. The dense residual remains active. Null 1 is the same matched draw throughout. The 100-draw means are above. Speed is Dense wall / Active wall for the full set of 196 matrices.

""")
def draw_frontier():
    from math import log10
    elements = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 940 600" role="img">',
                '<title>Held-out WikiText perplexity and Qwen projection speed at rank 8</title>',
                '<rect width="940" height="600" fill="#ffffff"/>',
                '<g font-family="sans-serif" fill="#1d3044">']
    def label(x,y,t,color="#1d3044",size=14,anchor="start"):
        elements.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" text-anchor="{anchor}">{t}</text>')
    def points(coords,color,width=2,dash="none"):
        data = " ".join(f"{x:.2f},{y:.2f}" for x,y in coords)
        elements.append(f'<polyline points="{data}" fill="none" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash}"/>')
    def xpos(k):
        return 84+(k-1)*12.6
    def py(a):
        return 298-41*(log10(a)-1)
    def sy(a):
        return 535-50*a
    label(84,30,"Qwen2.5-1.5B  /  WikiText-2 test prefix  /  R = 8",size=20)
    for a in [10,100,1000,10000,100000,1000000]:
        label(73,py(a)+4,f"{a:,}",anchor="end")
        points([(84,py(a)),(878,py(a))],"#e3e8ee",1)
    for a in range(4):
        label(73,sy(a)+4,f"{a}×",anchor="end")
        points([(84,sy(a)),(878,sy(a))],"#e3e8ee",1)
    for k in [1,8,14,24,32,40,48,56,64]:
        label(xpos(k),558,str(k),anchor="middle")
        for y,z in [(78,298),(375,535)]:
            points([(xpos(k),y),(xpos(k),z)],"#e3e8ee",1)
    label(84,59,"Perplexity  ·  log scale  ·  lower is better")
    label(84,359,"196 projections  ·  Dense / Active wall  ·  higher is better")
    for y,t in [(py(v["dense"]),"Dense FP16"),(py(1.05*f),"1.05 × Full"),(sy(3),"3× goal")]:
        points([(84,y),(878,y)],"#657488",1.4,"6 4")
        label(873,y-(26 if t=="1.05 × Full" else 6),t,"#47586c",13,"end")
    for metric,color,title,x in [("first","#31766c","Null draw 1",565),("active","#b34223","Active",724)]:
        label(x,59,title,color,15)
        points([(xpos(k),py(q[f"{k}/8"]["ppl"][metric])) for k in range(1,65)],color,2.4)
    for b,color,x in zip(batches,["#1c5193","#7c428b","#ad530d"],[587,690,793]):
        label(x,359,f"B={b}",color,15)
        points([(xpos(k),sy(rt[b][f"{k}/8"]["speed"])) for k in range(1,65)],color,2.4)
    label(481,585,"Active strips K out of 64",anchor="middle")
    elements.append("</g></svg>")
    (root/"frontier_v3.svg").write_text("\n".join(elements))


draw_frontier()
add("![Perplexity and projection speed for all 64 rank-8 budgets](frontier_v3.svg)\n")
table(header,[pareto(k) for k in ("10/4","10/8","14/8","14/16","24/8","32/8","48/8","64/8")])
add("### Real FP16 and packed times by shape at K=14, R=8\n")
table(["B","Input × output","Matrices","Dense ms","Active ms","Speed ×"],
      ([row["b"],"All" if row["shape"] is None else " × ".join(map(str,row["shape"])),row["layers"],
        f'{fmean(row["dense"])/1e6:.6f}',f'{fmean(row["runs"]["14/8"])/1e6:.6f}',
        f'{fmean(row["dense"])/fmean(row["runs"]["14/8"]):.5f}'] for row in d["real"]))
add("Shape groups use separate captures and are timed independently. The all-matrix timings are direct observations.\n")
add("### Complete integer sweep, R=8\n")
for b in batches:
    add(f'B={b} nondominated Active points by lower PPL and lower wall across all measured ranks are '+", ".join(k for k in q if optimal(b,k))+".\n")
table(header,[pareto(f"{k}/8") for k in range(1,65)])
add(f"""## Synthetic 4096 × 4096 stack, L=32

The synthetic arm preserves the V2 construction, seed 324, FP16 dense baseline with scaling, Full 64/0 diagnostic and Hermitian LUT router. Its speedup applies to shared synthetic routes. The real model uses 64/8 as its full quality baseline. These are distinct workloads.

The B=1 path uses SIMT GEMV. Larger batches use one FP16 dot with FP32 accumulation per 16-channel panel, no low-part MMA. Intermediate synthetic outputs stay FP32 for residual updates and auditing. B=32 uses BN=64, giving 64 output CTAs on {d["sms"]} SMs. This removes the 32-CTA grid limit. Achieved occupancy was not profiled. The U projection for B=8 and 32 shares X across all ranks in each 128-channel tile and reduces the partial sums separately. For B=32, R=8, the logical FP32 X and U reads per stack are 16.777216 + 4.194304 = 20.971520 MB, down from 268.435456 MB. This excludes partial buffers and makes no DRAM-counter claim. B=1 retains vector reductions.

Preheat took {(d["warm"][1]-d["warm"][0])/1e9:.6f} s. A deliberate idle interval let the controller return to normal before the live ramp. Each adaptive pair alternates AB then BA, shares a published sensor word, phase and budget, and executes successively before the next publication and within 50 ms of the sample timestamp. Null selects a shuffled table from lagged telemetry. The recorder defers starts after 46 ms. Across adaptive and forced regime comparisons, {sum(len(w["rows"]) for w in d["windows"] if w["policy"] in ("pair","switch")):,} pairs were retained and {sum(len(w["crossed"]) for w in d["windows"])} boundary pairs rejected. The live ramp and steady windows both contribute. Fixed uses separate forced-normal windows and Full and Dense run their own windows. The A/B pairing removes regime mix. A sub-epoch DVFS change can still occur.

Step wall starts before policy lookup and ends after event synchronization. It includes command writes, CUDA events and graph submission. It excludes between-pair pacing, logging, interlock waits and warm-up. CUDA events measure replay. Read tax charges the packed-word read, decode, route-table choice and graph selection. NVML W is weighted by each step's wall duration using its latest snapshot. J/step is W × mean wall seconds, and EDP is J/step × mean wall seconds. Both members of a pair use the same board sample. This estimates gross GPU energy with sensor lag, including idle draw. It cannot resolve sub-millisecond power differences or CPU consumption. All × columns use the same batch's Dense baseline.

""")
table(["B","Arm","Steps","Cool","Wall ms","Event ms","W","J/step","EDP J·s","Read ns","Tax %","Wall ×","EDP ×"],
      (line(b,arm) for b in batches for arm in ("Dense","Full","Fixed","MCP","Null")))
add("### Equal-budget pairing and regime changes\n")
table(["B","MCP vs Null wall %","Cool mix Δ","Live 14 ms","Live 10 ms","Drop %","Forced 14 ms","Forced 10 ms","Drop %"],
      ([b,f'{relative(p[b]["MCP"]["ms"],p[b]["Null"]["ms"]):+.5f}',"0",
        f'{p[b]["live0"]["ms"]:.6f}',f'{p[b]["live1"]["ms"]:.6f}',f'{drop(b,"live0","live1"):.5f}',
        f'{p[b]["forceFixed"]["ms"]:.6f}',f'{p[b]["forceCool"]["ms"]:.6f}',f'{drop(b,"forceFixed","forceCool"):.5f}'] for b in batches))
def paired_strata():
    for b in batches:
        for idx in (0,1):
            groups = [g for w in d["windows"] if w["b"]==int(b) and w["policy"]=="pair"
                      for g in w["rows"] if g[0][6]==idx]
            def contrast(g):
                return sum((r[2]-r[1])*(1 if r[0]=="MCP" else -1) for r in g)/1e3
            capped = sum(bool(s[g[0][5]>>8]["throttle"]&4) for g in groups)
            yield [b,("14/8","10/4")[idx],len(groups),capped,
                   *[f"{fmean(contrast(g) for g in groups if first is None or g[0][0]==first):+.5f}"
                     for first in (None,"MCP","Null")]]


add("Paired wall differences below are MCP minus Null in microseconds. A negative value favors MCP. Order sensitivity and the lag of the sampled 0x4 flag limit interpretation of small differences.\n")
table(["B","K/R","Pairs","0x4 pairs","All Δ µs","MCP first Δ µs","Null first Δ µs"],paired_strata())
longest = max((r[2]-r[1],r[3],w["b"],r[0]) for w in d["windows"] for group in w["rows"] for r in group)
gaps = [(y["ns"]-x["ns"])/1e6 for x,y in zip(s,s[1:])]
add(f"""The longest single observation was {longest[0]/1e6:.6f} ms wall and {longest[1]:.6f} ms event for B={longest[2]} {longest[3]}. It remains in the mean. Both Fixed and Adaptive meet ≥3× speed, ≥4× EDP gain, ≤5% MCP overhead and ≤0.1% policy tax. The forced comparison interleaves the two budgets on the same snapshots as a sensitivity check. The live drops all clear 15%. Live normal and cool observations can have different clocks and temperatures.

The 20 Hz SEIG-5 daemon keeps V2's five-channel diagonal filter and three spectral observations per tick. It enters cool at upper ≥0.98 and exits at ≤0.92, subject to 72 °C and 3,600 MiB soft overrides. It pauses new work at 78 °C until ≤75 °C. There were {len(s):,} samples, median spacing {median(gaps):.5f} ms and largest gap {max(gaps):.5f} ms including initialization. {sum(t["paused"] for t in s)} samples had the pause flag. {sum(bool(t["throttle"]&4) for t in s)} had the software power cap 0x4.

Across the complete trace, controller changes occurred at samples {", ".join(map(str,v["changes"]))}. From the post-idle ramp through the final synthetic window, samples [{d["cycle_start"]}, {d["cycle_end"]}), there were {len(v["cycle"])} changes. This exceeds the limit even though there were {len(v["chatter"])} consecutive-tick reversals. A separate CPU stress test with 100 alternating 74.39/74.41 W ticks between a high and low plateau produced no deadband reversals. It does not override the live result.

""")
table(["Sample","New K/R","GPU °C","Board W","Posterior upper","SM MHz","Throttle"],
      ([i,"/".join(map(str,x["action"])),x["gpu_c"],x["power_w"],f'{x["state"]["upper"]:.7f}',x["sm_mhz"],hex(x["throttle"])]
       for i in v["cycle"] for x in [s[i]]))
add("### Numerical checks\n")
table(["B","Arm","Worst local L2","Worst chain L2","Chain ≥0.001","Comparisons"],
      ([b,label,f'{max(max(x["local_l2"]) for x in checks):.9g}',f'{max(max(x["rel_l2"]) for x in checks):.9g}',
        sum(t>=.001 for x in checks for t in x["rel_l2"]),32*len(checks)]
       for b in batches for k,label in [(0,"Dense"),(64,"Full"),(14,"14/8"),(10,"10/4")]
       for checks in [[x for x in d["checks"] if str(x["batch"])==b and x["tiles"]==k]]))
add(f"""Local L2 uses the measured preceding input with an FP32 product. Chain L2 propagates an independent FP32 result through every layer. Both routed regimes include the active table and null table 19. No failed layers were discarded. Paired-RoPE Hermitian XOR passed 160/160 on GPU in FP64 and 160/160 in the FP32 router at positions 4095 and 1,000,000 for key counts 4 and 8. Peak normalized feature drift was {max(x["drift"] for x in d["xor"]):.9g}.

## Safety and reproducibility

The single guarded worker used {d["device"]}, sm_86, PyTorch {d["torch"]}, CUDA {d["cuda"]} and Triton {d["triton"]}. The supervisor measured {d["worker_seconds"]:.6f} s against 420 s. The run used offline mode, expandable segments, the isolated aletheia-gpu interpreter and the host guard with 12 GiB minimum and idle GPU required. Peak GPU temperature was {max(x["gpu_c"] for x in s)} °C. Fault samples under 0xc8 numbered {sum(bool(t["throttle"]&0xc8) for t in s)}. Peak PyTorch allocated / reserved / sampled NVML use was {d["peak_mib"]:.6f} / {d["reserved_mib"]:.6f} / {max(x["vram_mib"] for x in s):.6f} MiB, all below 4,096 MiB. Exit allocation was {d["allocated_exit"]} B and post-worker nvidia-smi read {d["post_exit_mib"]} MiB.

Run `./verify_v3.sh` for isolated CPU reconstruction from `replay_v3.json`. It hides CUDA, sets offline mode and compares `-I -B`, `-I -O -B` and `-I -B -W error` bytewise. Stderr was empty in all modes. The V3 source AST scan found zero bare assertions. The replay verifies the source and trace digests, recomputes decisions, metrics and gates from saved observations and checks operator evidence. It does not re-run the checkpoint or GPU products. All {len(v["detected"])} mutations were caught independently of the trace checksum.

Faults tested include {", ".join(v["detected"])}.

- Raw replay SHA-256 `{v["sha256"]}`
- Three-mode stdout SHA-256 `{h}` in `r4_v3.json`
- Preregistration SHA-256 `{d["sources"]["PREREG_LPI325C_REAL_LLM_GPU_V3.md"]}`
""")
(root/"GPU_ASYNC_HARDWARE_MCP_V3_REAL_LLM_REPORT.md").write_text("\n".join(out))
