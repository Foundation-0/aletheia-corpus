"""Render the V5 decision record using the verified replay."""
import json
import hashlib
from pathlib import Path
from statistics import fmean

root = Path(__file__).resolve().parent
d = json.loads((root/"replay_v5.json").read_bytes())
raw = (root/"r4_v5.json").read_bytes()
r = json.loads(raw)
if r["trace"]!="fff8a74147f146fd1ac0ae424f165790673d2e4178f703ff6632e3c359ee56d7" or hashlib.sha256(raw).hexdigest()!="2fd17daf52a924b6972182d11b83f3cae30a3f2dfac6d3a35b35b82374fe4ea1":
    raise RuntimeError("This narrative is specific to the sealed run and its audit.")
s = d["samples"]
t = r["stats"]
out = []
def add(x):
    out.append(x.strip()+"\n")
def table(header,rows):
    def line(v):
        return "| "+" | ".join(map(str,v))+" |"
    add("\n".join([line(header),line(["---"]*len(header))]+[line(v) for v in rows]))
def ms(b,k):
    return t[f"{b}-{k}"]["ms"]
def tag(x):
    return "PASS" if x else "FAIL"

add(f"""
# LPI-325e · GPU V5 · Qwen2.5-1.5B on RTX 3080 Laptop

**Overall verdict: {tag(all(x=="PASS" for x in r["verdicts"]))}**

The fused router removed the batch-one selection bottleneck. The measured 196-projection gains cleared all three speed floors. The mandatory paired overhead, routed Cool saving and logit KL tests failed. The 600-pair causal null computation exceeded 15 seconds. Its cached statistical replay is timed separately.
""")
table(["Gate","Decision","Binding evidence"],[
 ["KG-325e-1",r["verdicts"][0],"Normal 19.948621 PPL ≤ 21 and KL from Full 0.089523 ≤ 0.15. 600/600 wins on each of six endpoints, all Holm 6/601 < 0.01."],
 ["KG-325e-2",r["verdicts"][1],"B=2 read-on wall +3.21944% versus the +1.5% ceiling. B=2 is included in the worst pair test."],
 ["KG-325e-3",r["verdicts"][2],"Worst mean logit KL 0.08038010 exceeds 0.001. Cool saved 14.82799% against 15%."],
 ["KG-325e-4",r["verdicts"][3],f'{len(s)} NVML samples, {d["allocated_exit"]} B exit, {d["post_exit_mib"]} MiB post-exit and {len(r["faults"])}/{len(r["faults"])} faults caught per mode.']])
add(f"""
## Scope and calibration

One offline worker used {d["device"]}, sm_{d["sm"]}, {d["sms"]} SMs, PyTorch {d["torch"]}, CUDA {d["cuda"]} and Triton {d["triton"]}. Qwen/Qwen2.5-1.5B revision `{d["corpus"]["model"]}` resolves to weight blob `{d["corpus"]["weight"]}`. Salesforce/wikitext revision `{d["corpus"]["wiki"]}` supplies wikitext-2-raw-v1. The first 512 rows of each split are joined with double newlines and tokenized without added specials. The 2,049 train IDs and 1,025 test IDs match V3 and V4 exactly. No 256-ID substring overlaps. Only 2,048 train inputs enter weight and threshold calibration. Evaluation uses four independent causal windows with 256 next-token targets each.

Every block contributes Q, K, V, O, gate, up and down. The 196 matrices contain 1,310,195,712 weights. Embedding, tied head, biases and norms remain FP16. W4 uses the V4 train-second-moment weighted error minimum over nine clip multipliers from 1 to 0.8, symmetric codes −7…7 and one FP16 scale per 128 inputs. Storage totals 675,569,664 bytes at 4.125 bits/weight. All 196 packs were round-tripped. The trace includes hashes, nibble witnesses and scale counts.

Normal and Cool compare absolute SwiGLU output directly against one scalar per layer. Train-only lower order statistics at 65% and 75% come from histograms over 18,350,080 half magnitudes per layer. Ties are retained. Normal thresholds span 0.02035522–0.23291016, Cool 0.03182983–0.31860352. Realized train retention averages 35.0134% and 25.0112%. All 56 thresholds, ranks, tie and below counts are in `thresholds`. There is no test-based budget correction.
""")
add("## Held-out quality and ternary boundary")
rows=[]
for k,label in zip(("dense","100","35","25","ternary","protected"),("Dense FP16","Full W4","Normal","Cool","GPTQ ternary","GPTQ + W4 boundaries")):
    v=r["active"][k]
    rows.append([label,f'{v["ppl"]:.8f}',f'{v["kl"]:.9f}',"—" if v["full"] is None else f'{v["full"]:.9f}',f'{v["t"]:.7f}',f'{v["scaled"]:.7f}'])
table(["Arm","Raw PPL","KL Dense → arm","KL Full → arm","T*","PPL at T*"],rows)
add(f"""
Quality follows V4's decoded-operator protocol with FP16 fused matmuls and the V5 Triton threshold epilogue. Quality uses an independent full causal trajectory for each arm. The packed-kernel fidelity test below directly measures deviations. PPL is exp(mean NLL), KL is nats per target over the full vocabulary. T* is an in-sample diagnostic fitted independently per arm or draw across all 1,024 test targets. Safeguarded Newton solves for inverse temperature from centered softmax moments. Replay checks each update, convexity, raw loss agreement and stopping criterion.

The ternary fit took {d["gptq_s"]:.3f} s of cumulative GPTQ work including transfers. It rotates input groups and weights by orthonormal Hadamard-128. For each distinct layer input the full train Gram matrix receives 1% mean-diagonal damping. Reversed Cholesky gives G = U Uᵀ, with R = U⁻¹ and G⁻¹ = Rᵀ R. Each 128-column panel refits a scale with six iterations. A warp quantizes columns serially to −s, 0, +s and propagates (wᵢ − qᵢ)/Rᵢᵢ along row i of R. Matrix updates propagate residuals to all later panels. Two physical bits plus scales encode the log₂(3) ≈ 1.585-bit alphabet. Folded inverse rotations give effective FP16 weights for scoring.

Replacing all seven projections in layers 0, 26 and 27 alone cuts ternary PPL by {100*(1-r["active"]["protected"]["ppl"]/r["active"]["ternary"]["ppl"]):.2f}%. Both arms substantially improve on V4's diagonal-only 10,561.77. The protected result is still {r["active"]["protected"]["ppl"]/r["active"]["100"]["ppl"]:.2f}× Full W4 PPL. This PTQ rescue remains incomplete.
""")
add("### Six matched shuffled-null endpoints")
table(["Budget","Metric","Active","Null mean","Minimum","Maximum","Wins","Rank p","Holm p"],[
 [x["budget"],x["metric"],f'{x["active"]:.7f}',f'{x["mean"]:.6f}',f'{x["lo"]:.6f}',f'{x["hi"]:.6f}',f'{x["wins"]}/600',f'{x["rank"]}/601',f'{x["adjusted"]}/601'] for x in r["tests"]])
add(f"""
Each draw permutes the actual threshold mask's neuron labels independently at every layer. Applying the same permutation to all rows preserves per-token counts, within-layer intersections and unions exactly. Both budgets share permutations. This is a structured shuffled control. V4 used independent token priorities. Random FP64 keys are sorted only in the null generator, outside the router. Seeds are 325500000 + 100 × zero-based chunk offset + layer for offsets 0, 200, 400. The trace stores permutation hashes, token-count hashes, losses, KL and objective paths. Every shuffled trajectory recomputes attention and MLP states in batches of eight. No cached trajectory supplies multiple draws.

The KL test uses Dense as reference per V4. Full-first KL gates Normal separately. Each raw rank is (1 + number of null metrics ≤ active)/601, including ties against the active arm. Holm takes running maxima of sorted p multiplied by 6, 5, …, 1, capped at one. Floors are 1/601 = 0.001663894 and 6/601 = 0.009983361. Exact ranks assume exchangeability under this conditional randomization null. These are not population confidence statements.

**Runtime limitation.** Computing the 1,200 causal trajectories and moment caches took {d["null_seconds"]:.3f} s, including intermediate checkpoints. The under-15 s result applies only to the fast CPU replay of saved sufficient statistics. It loads the trace, validates budgets, replays Newton updates, reconstructs all endpoints and recomputes ranks and Holm. The initial successful replay took 0.101757 s as recorded in `verify_v5.log`.
""")
add("## Packed projection timing")
add("""
All timings use CUDA Graphs with the first B dense held-out rows per layer for QKV, O and gate/up. Gate/up directly feeds activation and down. Scope excludes attention, residuals, normalization, embeddings and the head. Separate FP16 and W4 residency windows each warm for at least two seconds per batch. The dense baseline uses cuBLAS with the same QKV and gate/up output fusions and a dense SwiGLU epilogue. The W4 graphs load uint32 words containing eight nibbles. B=1 uses eight 16-output stripes per 128-column tile with FP32 vector reductions, split 16 for small outputs and 2 for gate/up. Batched paths unpack adjacent outputs into FP16 tensor-core dot products with FP32 accumulation, split 8 for small outputs and 1 for gate/up.

The epilogue evaluates SiLU(gate) × up, compares against τ, zeroes inactive rows, computes per-tile union and prefix ranks and reserves compact ranges with an atomic add. A counter reset precedes compaction. No top-k or PyTorch index-gather kernel is on the routing path. The multiply reads compact indices and masks the last partial tile. All sampled compact lists were compared to explicit nonzero unions. Full W4 bypasses compaction.
""")
rows=[]
for b in (1,2,8,32):
    g=r["gains"][str(b)]
    chosen=d["dispatch"][str(b)]
    v=t[f"{b}-stack_{chosen}"]
    rows.append([b,chosen]+[f"{ms(b,k):.5f}" for k in ("fp16_stack","stack_100","stack_35","stack_25")]+[f'{v["event"]:.5f}',f'{g["speed"]:.5f}',f'{g["edp"]:.4f}'])
table(["B","Used %","FP16 ms","W4 dense ms","Sparse 35 ms","Sparse 25 ms","Used event ms","Speed ×","EDP ×"],rows)
add(f"""
The fixed regime dispatch selects sparse for 1 and 2, dense for 8 and 32. B=1, 8 and 32 exceed 2.40×, 1.40× and 1.25×. Dense W4 beats Normal union at 8 and 32. Full W4 B=1 streams an effective {675.569664/ms(1,"stack_100"):.2f} GB/s versus V4's 167.7, missing the 250 GB/s aspiration. This divides nominal packed bytes by wall time. It is not a DRAM counter. Separate windows can vary in clock and power. In particular Cool's B=1 full-stack time exceeded Normal's despite fewer active neurons.
""")
add("### Batch-one isolation across 28 layers")
rows=[]
for scope,label in (("core","Multiply only"),("routed","SwiGLU through down"),("mlp","Gate/up through down")):
    fp,w,n,c=[ms(1,k) for k in ("fp16_"+scope,scope+"_100",scope+"_35",scope+"_25")]
    rows.append([label]+[f"{x:.6f}" for x in (fp,w,n,c,fp/n,w/n)]+[f"{100*(1-c/n):.5f}%"])
table(["Scope","FP16 ms","Full W4 ms","Normal ms","Cool ms","FP16 / N","Full / N","Cool saving"],rows)
add(f"""
V4 core Normal was 0.639107 ms, routed Normal 1.993414 ms and routed Full 1.271844 ms. The 0.638× comparison concerns routed down alone. V4 did not publish an isolated gate/up-through-down baseline. V5 routed Normal minus prepared core is {(ms(1,"routed_35")-ms(1,"core_35"))*1000:.2f} µs across all layers versus V4's 1,354 µs. This difference includes the activation and independent window variation. Routed down beats the 1.6× W4 objective, and the complete MLP beats 1.50× versus FP16. The required Cool reduction misses by {15-r["drop"]:.5f} percentage points. Normal and Cool timing taps retain only 22.156% and 14.109% at B=1. These first-token results should not be extrapolated to the full token distribution or compared as fixed-count V4 workloads.
""")
add("### Union law and measured coverage")
table(["Budget","B","Beta-binomial %","All test groups %","Min %","Max %","Timing taps %"],[
 [p,b]+[f'{100*r["unions"][f"{p}-{b}"][k]:.4f}' for k in ("prediction","mean","lo","hi")]+[f'{100*r["local"][str(b)]["tap"][i]:.4f}']
 for i,p in enumerate((35,25)) for b in (1,2,8,32)])
add("""
The beta-binomial prediction is 1 − ∏ᵢ₌₀…ᴮ⁻¹ ((1−p)κ+i)/(κ+i) with κ fixed at 8.2 and p the nominal fraction. The measured counts cover all 28 layers and 1,024/B disjoint groups per layer of each active causal arm. V4 fixed-k Normal unions of 90.84% and 99.77% at 8 and 32 are historical comparators. Absolute train thresholds permit realized budgets to shift with the data.
""")
add("### Paired read and energy accounting")
rows=[]
for b in (1,2,8,32):
    g=r["gains"][str(b)]
    v=t[f'{b}-stack_{d["dispatch"][str(b)]}']
    fp=t[f"{b}-fp16_stack"]
    rows.append([b,v["n"],f'{ms(b,"fixed"):.6f}',f'{v["ms"]:.6f}',f'{g["overhead"]:+.5f}%',f'{g["tax"]:.6f}%',f'{fp["power"]:.3f} / {v["power"]:.3f}',f'{fp["energy"]:.6f} / {v["energy"]:.6f}'])
table(["B","Pairs","Fixed ms","Read ms","Paired Δ","Read tax","FP16 / used W","FP16 / used J"],rows)
add(f"""
Each pair alternates execution order within one 50 ms sample period. Both replay the same regime-selected graph. Read-on reloads the published word and looks up the graph, fixed reuses the snapshot and preselected graph. This isolates a host snapshot with a fixed regime. The controlled load below exercises actual state changes. {sum(len(w["crossed"]) for w in d["windows"])} pairs crossed an epoch and were excluded. The worst mean direct read fraction is below 0.1%. It excludes sampler thread work. The paired wall criterion includes synchronized events, host scheduling and GPU variation. At B=2 mean CUDA events are {t["2-stack_35"]["event"]:.6f} vs {t["2-fixed"]["event"]:.6f} ms, so the wall gap cannot be ascribed solely to the host read. The +1.5% limit still fails.

Energy is mean(step seconds × corresponding NVML W), EDP is mean energy × mean wall. The B=1 gain clears 5×. The 20 Hz power feed has lag and repeated values across neighboring steps. Treat energy and EDP as estimates.
""")
add("## Numerical integrity")
table(["B","Max local rel-L2","Fusion rel-L2","Full KL","Normal free","Normal frozen","Cool free","Cool frozen"],[
 [b,f'{r["local"][str(b)]["max"]:.10f}',r["local"][str(b)]["parity"]]+[f'{r["logits"][f"{b}-{p}"][key]:.9f}' for p,key in ((100,"free"),(35,"free"),(35,"frozen"),(25,"free"),(25,"frozen"))] for b in (1,2,8,32)])
add("""
All 112 layer/batch records include Q, K, V, O, gate, up and three down paths against FP32 on the identical inputs and decoded weights with TF32 disabled. The maximum is L9 O at B=1. Concatenated separate projections and fused outputs agree to zero relative L2. Live Hermitian paired-RoPE XOR succeeded on 160/160 cases at positions 4,095 and 1,000,000 on the 4×4 and 8×8 grids, with FP64 features and FP32 LUT routing.

Logit KL uses the first B held-out tokens through all 28 causal blocks and the tied output head. Each entry averages KL(FP32 W4 reference ∥ packed kernel) across those positions. The FP32 shadow either rethresholds its own activations or freezes the actual kernel's masks. The largest mean occurs at B=32 Cool with fresh decisions. The largest individual KL there is 0.703265 at zero-based position 27. The frozen comparison greatly reduces sparse discrepancies. Full W4 alone still misses 0.001 at 1 and 2. The deployed paths alone are below 0.001 at 1, 8 and 32, but B=2 Normal fails. No √28 bound or layer exclusion is used.
""")
add(f"""
## Diode-coupled SEIG-5

Start was {s[d["start_seq"]]["gpu_c"]}°C after {d["precool_s"]:.3f} s of precooling. The diagonal Woodbury–Schur state observes GPU °C / 75, VRAM MiB / 8192, power W / 80, SM MHz / 2100 and utilization percent / 125. Temperature updates every tick. Two more observations minimize the largest posterior variance then the trace. Entry uses the largest posterior mean plus one standard deviation ≥0.98 and exit ≤0.92, with direct overrides at 72°C or 3,600 MiB. Pauses start at 78°C until ≤75°C.

The controlled 3 s tensor-core burst followed steady samples [35,47), used [47,107) for load and [107,187) for recovery. Normal issued four 3,072-square FP16 products per group and Cool three. Counts were {d["stress_steps"][0]} and {d["stress_steps"][1]} groups. The steady GPU was 58°C. Entry at sample 77 was power-led at 65°C, score 1.005673. Exit at 118 was 62°C, score 0.915824. Dwell was 41 ticks. Later, sample 427 provided a diode-led entry at 70°C, score 0.989277 while the power component was 0.9305. The first 72°C sample was 715, 14.480 s later. Across the trace the live edges were {r["cycle"]["edges"]}, with {r["cycle"]["chatter"]} single-tick reversals.
""")
add(f"""
## Guard, observability and verification

`./run_v5.sh` executed the requested host guard with `--exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 360`, CUDA device 0, offline Hugging Face, expandable allocator segments and the isolated aletheia-gpu interpreter. Preflight observed 12.82 GiB available and 2 MiB used on the idle GPU. One worker ran for {d["worker_seconds"]:.3f} s. Peak allocated, reserved and sampled device memory were {d["peak_mib"]:.4f}, {d["reserved_mib"]:.2f} and {max(v["vram_mib"] for v in s):.2f} MiB. Exit allocation was {d["allocated_exit"]} bytes and post-context nvidia-smi was {d["post_exit_mib"]} MiB.

The 20 Hz thread recorded {len(s)} samples, peak {max(v["gpu_c"] for v in s)}°C, {sum(v["paused"] for v in s)} paused samples and longest gap {max(v["ns"]-u["ns"] for u,v in zip(s,s[1:]))/1e6:.3f} ms. No sampled throttle mask intersected 0xc8. NVML supported event bits {hex(d["sensors"]["supported"])} allowed the Xid watch {hex(d["sensors"]["watch"])}. No Xid was observed. ECC event bits were unavailable on this GPU, so no independent ECC count can be certified. The mask covers hardware slowdown, thermal slowdown and power-brake signals. Sampling cannot exclude events between ticks.

Run `./verify_v5.sh` in this directory. It hides CUDA, compares complete stdout of `-I -B`, `-I -O -B` and `-I -B -W error` and writes `r4_v5.json`. All three outputs matched. AST checks found zero bare asserts. Each mode caught {len(r["faults"])}/{len(r["faults"])} in-memory faults without using a checksum to detect the mutations. These cover split leakage, bit packing, Cholesky metadata, thresholds, budgets, loss paths, XOR, telemetry, interlocks, dispatch and timing. Full names and rejection reasons appear under `faults`. The replay validates evidence and rederives decisions. It cannot reconstruct unsaved logits, GPU execution or missing sensor samples. Gate 4 passes on the specified sampled mask, cleanup and three-mode audit.

* Trace SHA-256 `{r["trace"]}`
* CPU stdout SHA-256 `{hashlib.sha256(raw).hexdigest()}`
* Source hashes, thresholds, arithmetic witnesses, window observations, timing pairs, sensor history and all 1,200 shuffled outcomes are in `replay_v5.json`. The launcher refuses to overwrite it.
""")
(root/"GPU_ASYNC_HARDWARE_MCP_V5_REAL_QWEN_REPORT.md").write_text("\n".join(out))
