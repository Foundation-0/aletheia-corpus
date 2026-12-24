"""Render the tables from the verified CPU replay. No CUDA imports."""
import json
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parent
d = json.loads((root/"replay_v4.json").read_bytes())
r = json.loads((root/"r4_v4.json").read_bytes())
if r["sha256"]!=hashlib.sha256((root/"replay_v4.json").read_bytes()).hexdigest():
    raise RuntimeError("trace mismatch")
q = r["quality"]["arms"]
numeric = r["numeric"]
perf = r["timing"]
batches = ("1","8","32")
normal,cool,full = [q[f"w4-{p}"]["active"] for p in (35,25,100)]
dense = r["quality"]["dense"]
cycle = r["cycle"]
lines = []
add = lines.append


def table(header,rows):
    add("| "+" | ".join(header)+" |")
    add("|"+"---|"*len(header))
    for row in rows:
        if len(row)!=len(header):
            raise RuntimeError("column count")
        add("| "+" | ".join(map(str,row))+" |")
    add("")


add(f"""# LPI-325d · Qwen2.5-1.5B on RTX 3080 Laptop · V4

**Overall FAIL.** W4 kept the base healthy. Active routing beat every shuffled draw even after temperature fitting. The 100-draw design cannot establish Holm-adjusted significance below 0.01. The sparse core saved time at batch one, but routing consumed the savings. The full stack missed the wall and energy-delay thresholds at every batch size.

| Locked gate | Verdict | Binding evidence |
|---|---|---|
| KG-325d-1 | **PARTIAL** | Full/Dense {full['ppl']/dense['ppl']:.4f}. Normal/Full {normal['ppl']/full['ppl']:.4f}, with KL(Full ∥ Normal) {normal['kf']:.6f} satisfying the 0.25 alternative. Raw rank p = 1/101. Holm across six tests = 6/101. No corrected pass. |
| KG-325d-2 | **FAIL** | Normal wall gains 1.871×, 1.250×, 1.122× against 3.0×, 2.5×, 2.5×. EDP gains 3.576×, 1.590×, 1.297× against 4×. B=1 routed down speed 0.638× against 1.5×. Pair overhead and read tax pass. |
| KG-325d-3 | **FAIL** | Two transitions and zero one-tick reversals. Cool PPL +{cool['ppl']/normal['ppl']-1:.2%}. Routed down wall fell only 5.49%, 5.74%, 1.42% against 15%. Local kernels and XOR pass. The 28-block error bound fails. |
| KG-325d-4 | **PASS** | {len(d['samples'])} device samples, no 0xc8 bits. Peak NVML {r['nvml_peak']:.2f} MiB. Exit {d['allocated_exit']} B, post-exit {d['post_exit_mib']:.1f} MiB. Three isolated modes matched and caught {len(r['faults'])}/{len(r['faults'])} planted faults. |

All four gates are mandatory. PARTIAL earns no waiver. Results below use batch order 1, 8, 32.

## Model and split

One offline run used `Qwen/Qwen2.5-1.5B` revision `{d['corpus']['model']}` and `Salesforce/wikitext` revision `{d['corpus']['wiki']}`, configuration `wikitext-2-raw-v1`. Resolved weight blob ID was `{d['corpus']['weight']}`. Both split identities and token arrays match the V3 trace byte for byte after JSON decoding. The tokenizer uses the first 512 rows of each split joined by double newlines without special tokens. Train supplies 2,048 input positions. The 1,025 test IDs give four independent causal windows of 256 inputs and the next 256 targets shifted by one. No shared 256-ID substring was found. Calibration finished before test evaluation.

All 28 blocks use Q, K, V, O, gate, up and down. The embedding and tied output head, biases and norms stay FP16. The 196 projections contain {sum(m['w4']['roundtrip'] for m in d['matrices']):,} weights. Each group of 128 has a half scale and 128 symmetric codes from −7 to +7. Two adjacent output codes share a byte with offset seven. That costs 4.125 bits per weight or 675,569,664 bytes. All 196 code arrays and dequantized matrices passed exact round trips on device. Replay checks the counts and saved nibble witnesses, with packed and scale hashes per matrix.

The fixed RTN rule chooses the least train-activation-weighted squared error per group over nine clipping factors from 1.00 down to 0.80 in 0.025 steps. No scheme was selected on test. Column norms come from each decoded down weight. Every token selects the largest unsorted k values of |SiLU(gate) × up| times that norm. The mask operates only on the 8,960 down inputs. Normal keeps 3,136, Cool keeps 2,240. No input permutation or explicit full sort is used. Shuffling uses independent uniform priorities per layer and token, equivalent in distribution to randomly assigning ranks, with seed 325400000 + 100 × draw + layer. The same draw ID couples budgets. All layers rerun on each arm's own hidden states.

## Held-out quality

PPL is exp(mean token NLL). KL is in nats per target with Dense as the first argument unless marked Full. The causal runs decode the packed operators for FP16 linear algebra. Latency uses the packed kernels separately. Dense PPL was {dense['ppl']:.8f} against 15.29926 in V3. The target arrays match exactly. V4 processes the test separately and projects all 1,024 logits rows together, so the floating-point results differ slightly.

The full W4 limit is min(18.4, 1.20 × Dense) = {min(18.4,1.2*dense['ppl']):.6f}. Normal exceeds the +10% PPL target by {(normal['ppl']/full['ppl']-1.1)*100:.2f} percentage points. Its KL to Full passes. Its KL to Dense is {normal['kl']:.6f} and would exceed 0.25 if Dense were used as comparator.

Null columns show arithmetic means of draw-level metrics. The sweep uses one draw outside 25% and 35%. At 100% every shuffle necessarily keeps all channels, so the active value is the exact null identity without a separate draw.
""")
rows = []
for pct in (15,20,25,35,50,70,100):
    obj = q[f"w4-{pct}"]
    v = obj["active"]
    def mean(field):
        return obj[field]["mean"] if obj["n"] else v[field]
    rows.append([pct,obj["n"],f"{v['ppl']:.5f}",f"{v['kl']:.6f}",f"{v['kf']:.6f}",f"{v['t']:.5f}",f"{v['scaled']:.5f}",
                 f"{mean('ppl'):.5f}",f"{mean('kl'):.6f}",f"{mean('t'):.5f}",f"{mean('scaled'):.5f}"])
table(["Kept %","Draws","PPL","KL Dense","KL Full","T*","PPL at T*","Null PPL","Null KL","Null T*","Null PPL at T*"],rows)
add(f"""Dense T* = {dense['t']:.6f}, giving PPL {dense['scaled']:.6f}. Temperature fitting is an in-sample diagnostic on the held-out logits, separate from weight calibration. It fits a single inverse temperature β = 1/T per arm or draw over all 1,024 targets. The objective is convex. A safeguarded Newton search uses the mean softmax logit minus the target logit for the derivative and mean softmax variance for curvature. Maximum absolute final derivative was {max(abs(v['opt'][-1][-2]) for v in d['quality']):.3g}. Replay checks raw loss agreement, convexity, derivatives and the fitted ranking. This comparison controls a global scalar temperature. It does not exclude all distributional confounding.

### Anti-null audit

The minimum null is the hardest draw to beat. Reductions use 1 − Active/Null. Holm covers the two budgets times raw PPL, KL and scaled PPL. No draw was dropped.
""")
rows = []
for pct in (35,25):
    obj = q[f"w4-{pct}"]
    for key in ("ppl","kl","scaled"):
        v = obj[key]
        rows.append([pct,key,f"{v['wins']}/100",f"{v['lo']:.5f}",f"{v['hi']:.5f}",f"{v['worst']:.4%}",f"{v['gain']:.4%}",f"{v['p']:.8f}",f"{v['holm']:.8f}"])
table(["Kept %","Metric","Wins","Min null","Max null","Worst reduction","Vs mean","Rank p","Holm"],rows)
add("""The one-sided finite randomization rank p is (1 + count of nulls ≤ Active)/101, following V3. This is exact under the exchangeable-rank null, conditional on the fixed evaluation design. It is not a corpus-level confidence interval. The preregistered raw p < 0.01 passes along with 90% PPL reduction and 80% KL reduction. The brief additionally asks for Holm correction. Even a two-test family as in V3 yields 2/101 = 0.019802. The six-test value 0.059406 misses 0.01. Treating the repeated comparisons to one fixed Active as independent paired sign tests would change the hypothesis.

### True ternary companion

The groupwise 128-point orthonormal Hadamard transform precedes ternarization. The train-only second moments of rotated inputs give a diagonal Hessian metric with 1% damping. Six scale updates minimize weighted error at the current threshold. This is the diagonal variant, without Cholesky error feedback. The three levels have log₂(3) ≈ 1.585 bits of alphabet capacity. Physical packing uses two-bit codes plus a half scale, or 2.125 bpw. All 196 ternary code round trips passed. The inverse rotation is folded into FP16 effective weights for quality evaluation. One shuffled draw per sparse budget is descriptive.
""")
rows = []
for pct in (100,35,25):
    obj = q[f"w2-{pct}"]
    for name in (["Full"] if pct==100 else ["Active","Null"]):
        v = {k:obj[k]["mean"] for k in ("ppl","kl","t","scaled")} if name=="Null" else obj["active"]
        rows.append([pct,name,*[f"{v[k]:.8f}" for k in ("ppl","kl","t","scaled")]])
table(["Kept %","Arm","PPL","KL Dense","T*","PPL at T*"],rows)
add("""Full ternary already collapses on these pretrained weights. Temperature fitting leaves PPL above 4,000. This establishes the failure of this PTQ recipe only. No QAT model or alternative ternary training run was measured.

## CUDA Graph projection stack

Each replay covers all 196 real matrices using the first B held-out dense input rows per tap. QKV (1,536 → 2,048) and gate/up (1,536 → 17,920) are concatenated along output channels. Dense uses the same fusions. QKV, O and MLP inputs come from the reference forward pass. The gate/up output feeds SwiGLU and down directly. These projection timings exclude attention, residuals, normalization, embedding and the vocabulary head.

The W4 kernel splits K eight ways for outputs up to 2,048, reduces FP32 partials, and uses a single partition for the large gate/up output. B=1 uses a vector reduction. B=8 and 32 use FP16 tl.dot with FP32 accumulation. Offline sm_86 PTX inspection found mma.sync for both batched paths. The SwiGLU kernel fuses activation and score generation. Unsorted top-k selection is a separate GPU operation. The one-token kernel directly gathers selected input rows of the packed weight. At larger B the router scatters token masks, compacts the union with a prefix sum and atomic offsets, then feeds a shared tensor-core multiply with masked activations. Storage uses exactly 70 groups. A final partial union tile is masked.

Dense and packed graphs use separate residency windows to stay below 4,096 MiB. Each batch and residency phase warms for at least two seconds. Normal, Cool and Adaptive are paired against fixed random priorities at the same budget. The replay order alternates A/B and B/A with one published word and a 50 ms boundary check. Graphs reuse the held-out taps and random tables. Timing Null is a cost control, separate from the 100 quality draws. No timing pairs crossed the epoch boundary. Dense and Full use separate unpaired windows.

Wall is synchronized host time including dispatch and CUDA event recording. Estimated energy per step is the mean of each step duration multiplied by its NVML power sample. EDP multiplies this mean energy by mean wall time. Power is sampled at 20 Hz, so paired steps share a reading. Window transients can bias these estimates. In particular B=32 Full averaged only 33.45 W after recovery. Its EDP estimate is retained and should be interpreted cautiously.
""")
rows = []
for b in batches:
    for name in ("Dense","Full","Normal","Null35","Cool","Null25","Adaptive","NullAdaptive"):
        v = perf[b][name]
        rows.append([b,name,v["n"],f"{v['ms']:.5f}",f"{v['event']:.5f}",f"{v['watts']:.3f}",
                     f"{v['joules']:.6f}",f"{v['speed']:.4f}",f"{v['edp_gain']:.4f}",f"{v['tax']:.4%}",
                     f"{v['over']:+.3%}" if "over" in v else "—"])
table(["B","Policy","Steps","Wall ms","Event ms","W","J/step","Speed ×","EDP gain ×","Read tax","vs null"],rows)
add("""Adaptive chose Cool on every admitted timing pair. The separate ramp below exercised both states. The maximum routing overhead was +4.644% at B=32 Normal, inside +5%. The telemetry tax measures the host snapshot and graph decision divided by total wall, excluding the asynchronous sampler. Even the highest mean across all microbenchmarks was below 0.1%.

### Where the down-projection gain went

Routed includes activation, scoring, selection, compaction where needed and the multiply. Core reuses prepared activations and indices. Each row covers 28 down projections. The routed row governs the gate.
""")
rows = []
for b in batches:
    for key in ("Down","Core"):
        f,a,c = [perf[b][key+k]["ms"] for k in ("Full","35","25")]
        rows.append([b,key,f"{f:.6f}",f"{a:.6f}",f"{c:.6f}",f"{f/a:.4f}",f"{f/c:.4f}",f"{1-c/a:.3%}"])
table(["B","Scope","Full ms","35% ms","25% ms","Full/35 ×","Full/25 ×","35→25 drop"],rows)
add("""The B=1 multiply alone cleared 1.5× and 15%. At 35%, adding the router changed the measured time from 0.639 to 1.993 ms. The corresponding Full path took 1.272 ms. This erases the useful core saving. At larger batches the active union also leaves little weight traffic to skip.

The following counts cover every layer and every contiguous group of B test rows in the causal W4 run. They measure the fraction of the 8,960 inputs with any nonzero routed activation. Timing uses the first B reference taps instead. The trace separately records the executed union at those taps.
""")
rows = []
for b in batches:
    for pct in (35,25):
        v = numeric["unions"][f"{b}-{pct}"]
        rows.append([b,pct,28*1024//int(b),f"{v['mean']:.4%}",f"{1-v['mean']:.4%}",f"{v['lo']:.4%}",f"{v['hi']:.4%}"])
table(["B","Budget %","Groups","Mean union","Skipped","Min union","Max union"],rows)
add(f"""## One isolated SEIG-5 stress cycle

The cycle was fixed before measurement. After two seconds idle it recorded baseline [2171, 2182), a 2.5 s sustained B=32 adaptive load [2182, 2232), then three seconds of recovery [2232, 2292). It used {cycle['steps']-cycle['cool']} Normal steps and {cycle['cool']} Cool steps. The V3 five-channel filter selects three observations per tick and uses the maximum posterior mean plus one standard deviation. The Schmitt thresholds are 0.98 and 0.92. GPU temperature at or above 72°C or VRAM at or above 3,600 MiB also requests Cool.

The live edges were {cycle['edges']}. At 2194 the raw temperature reached 73°C with posterior upper value 0.913775. The temperature override triggered entry before the upper threshold. At 2259 the upper value was 0.917743 and the GPU was at 70°C. This gave 65 ticks of dwell, two transitions and no one-tick reversal. A separate CPU reconstruction using only the 0.98/0.92 band on the same recorded posterior gave edges {cycle['pure']}. The live entry therefore cannot be attributed solely to crossing 0.98. This reconstruction is not a second load cycle.

## Numerical audit

All 84 layer/batch comparisons had zero unequal elements for both fused QKV and fused gate/up against unfused Triton. Held-out projection errors compare to FP32 linear algebra on the same decoded weights and selected FP16 activations with TF32 disabled. Maximum relative L2 by batch was {', '.join(format(numeric['local'][b],'.9f') for b in batches)}, all below 0.0005. Live paired-RoPE Hermitian XOR passed 160/160 at positions 4,095 and 1,000,000 for the 4×4 and 8×8 grids. Replay checks FP64 features, FP32 scores and selected LUT rows.

The chain test runs 28 actual residual transformer blocks on the first B tokens, including causal attention. Each arm has its own continuous FP32 shadow using its native weights or decoded W4 values. Active masks are frozen to the executed path at each layer. The local chain error compares one full block against FP32 on the same incoming state. This is distinct from the projection-only kernel test. The chain bound uses 1.25 × √28 × RMS of those 28 block-local errors. Dense is the native FP16 baseline. Final error must be below Dense and within its own bound.
""")
rows = []
for b in batches:
    for pct in (0,100,35,25):
        v = numeric["chains"][f"{b}-{pct}"]
        base = numeric["chains"][b+"-0"]["final"]
        rows.append([b,pct or "Dense",*[f"{v[k]:.8f}" for k in ("rms","bound","final","peak")],
                     "—" if not pct else "yes" if v["final"]<base else "no",
                     "yes" if v["final"]<=v["bound"] else "no"])
table(["B","Arm %","RMS local","Bound","Final","Max chain","Below Dense","In bound"],rows)
add(f"""Normal exceeds the Dense final error at each B. Cool beats Dense but misses the random-walk bound. The block data include rounding, attention, nonlinearities and residual propagation. They do not isolate a single cast as the cause.

## Safety and replay

One guarded worker ran for {d['worker_seconds']:.3f} s on {d['device']} (sm_86) with PyTorch {d['torch']}, CUDA {d['cuda']} and Triton {d['triton']}. The wrapper used the requested 12 GiB available-memory floor, GPU-idle requirement and 420 s timeout. The telemetry thread hard-stops on any 0xc8 bit. Peak allocated was {d['peak_mib']:.4f} MiB, reserved {d['reserved_mib']:.2f} MiB and sampled device-wide {r['nvml_peak']:.2f} MiB. Peak sampled GPU temperature was {max(s['gpu_c'] for s in d['samples'])}°C, with {sum(s['paused'] for s in d['samples'])} paused samples. The longest telemetry sample gap was {max((y['ns']-x['ns'])/1e6 for x,y in zip(d['samples'],d['samples'][1:])):.3f} ms. Sampling cannot rule out shorter unobserved events. Worker allocation on exit was zero bytes and parent nvidia-smi reported {d['post_exit_mib']:.1f} MiB.

Run `./verify_v4.sh` from this directory. It hides CUDA and uses the isolated aletheia-gpu interpreter in normal, optimized and warnings-as-errors modes. It compares complete stdout byte for byte before saving `r4_v4.json`. The audit checks the trace seal and live sources, reconstructs metrics from losses, moments, sensor states and per-step observations, and runs mutation tests without using the file hash to detect them. It does not rerun inference from weights or reconstruct unsaved logits.

* Trace SHA-256 `{r['sha256']}`
* CPU stdout SHA-256 `{hashlib.sha256((root/'r4_v4.json').read_bytes()).hexdigest()}`
* Detected mutations ({len(r['faults'])}) — {', '.join(r['faults'])}.

The trace includes all 217 quality rows, fitted-temperature paths, 28-layer error vectors, union counts, graph timing observations, cycle boundaries and the sensor ring. The live launcher refuses an existing trace. The only live invocation used `./run_v4.sh`. No second GPU run was used to tune thresholds or select outcomes.
""")
(root/"GPU_ASYNC_HARDWARE_MCP_V4_REAL_QWEN_REPORT.md").write_text("\n".join(lines))
