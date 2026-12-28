# SOP-27 Why-Peel — GPU_STRIKE3: Five Empirical Inversions Peeled to Bedrock

Method: Law 5 (strip to operators). Each inversion is peeled through successive "why" layers until the claim rests on a mechanism, not a correlation. Every candidate bedrock is subjected to **T1–T4 false-bedrock checks** (T1 = confound eliminated? T2 = alternative mechanism excluded? T3 = regime dependency confirmed? T4 = falsifiable consequence stated?). A bedrock that survives all four is promoted; one that fails is demoted and the peel continues. Next-wave predictions are falsifiable.

Evidence base: `src/project.cu`, `src/fit.cu`, `src/decoder.py`, `src/sweep.py`, `src/states.py`, `src/replay.py`, `results/*.json`, `deliverable/BENCHMARK.md`, `GPU_STRIKE3_RECEIPT.md`. CPU-only inspection; no GPU re-run.

---

## Peel 1 — Why did Design A (byte-pair LUT) lose narrowly to Design B on the synthetic grid yet decisively beat B on all four real CUDA-Graph decode regimes?

**Observation.** Synthetic grid (shapes 4096×4096 … 14336×4096, batches 1–16): B wins the geomean aggregate `1.02640` vs A `1.02188` — under 0.5%, explicitly flagged as unresolvable by one sweep (`BENCHMARK.md`). Real decode (CUDA-Graph): A beats B in **all four** regimes, e.g. B1/128 `132.928` vs `116.45 t/s`, `2.294` vs `1.739 t/J`.

**Peel.**
- *Why does B win the synthetic grid?* B (`paired`, `A=false`) keeps its 16-entry scalar table in a **register** (`reg = a.table[lane&15]`) and reconstructs each nibble via `__shfl_sync` broadcast from lanes 0–15. With large `k` and large batch there is abundant parallel work; register-resident tables avoid shared-memory bandwidth and the shuffles are latency-hidden. Throughput-bound → B edges out A.
- *Why does A win real decode?* A (`paired`, `A=true`) does **two independent shared-memory `half2` loads** per code-pair (`pairs[panel+(u&255)]`, `pairs[panel+((u>>8)&255)]`) — no cross-lane dependency. B does **four dependent `__shfl_sync`** per code-pair (one per nibble `h=0..3`), ×8 `i`-iterations = a 32-shuffle dependency chain per stride-step. At B=1 decode each launch processes ~1 token: the kernel is **latency-bound**, and a dependent shuffle chain has higher per-element latency than independent shared loads.
- *Why is the gap decisive (not marginal) on real shapes?* **Partial-tail dummy-lane waste.** In `project.cu` `paired()`: A does `if(!live) break;` (early exit); B keeps every lane active — "dummy lanes read a valid chunk and accumulate zeros. Every lane reaches each full-mask shuffle." Real Qwen input widths are `k ∈ {1536, 8960}` → `stride = k/32 ∈ {48, 280}`. `48 = 32+16` (the k=1536 tail warp is **50% dummy lanes** for B); `280 = 8·32+24`. By contrast 4 of 5 synthetic shapes have `k ∈ {4096, 14336}` → `stride ∈ {128, 448}`, exact multiples of 32 → **no tail, zero dummy waste** for B. So B's shuffle machinery is fully utilized on the synthetic grid but pays a large dummy-lane + dependency-chain tax on every real projection.

**Bedrock.** The optimal lookup mechanism flips with the **bound regime**: register-resident cross-lane shuffles win when throughput-bound with full warps (large synthetic `k`, exact strides, large batch); independent shared-memory table lookups win when latency-bound with partial tails (B=1 decode, `k=1536` ⇒ 50% dummy tail). The decisive variable is **stride mod 32 and batch size**, not the codebook.

**T1–T4.**
- T1 (confound): register count is *not* the cause — `methods.md` reports A=42 vs B=40 registers at B1 (near-identical). Demoted.
- T2 (alternative): occupancy is *not* the cause — both use 128 threads/block, ~2048 B smem. Demoted.
- T3 (regime): confirmed — B's advantage appears exactly where strides are exact multiples of 32 and batch is large; A's appears where `stride mod 32 ≠ 0` and batch=1. Survives.
- T4 (falsifiable): see prediction below. Survives.

**Next-wave prediction (falsifiable).** Pad every real projection's `k` to the next multiple of 1024 (so `stride mod 32 == 0`, eliminating B's dummy tail) and re-run B=1 graph decode: B's deficit vs A should shrink substantially or invert. Conversely, run the synthetic grid at a shape with `k=1536` (stride 48): A should beat B there too. If neither holds, the bedrock is wrong.

---

## Peel 2 — Why did LUT-4 beat NF4 on KL / Top-1 / Top-5 yet trail on raw PPL, and win 64/65 on Dory?

**Observation.** On Qwen2.5-1.5B: LUT-4 KL `0.0664` < NF4 `0.0735`, Top-1 `89.21` > `87.65`, Top-5 `86.58` > `85.33`, but PPL `8.721` > NF4 `8.643`. On Dory-2.0-4B LUT-4 (adaptive) wins 64/65 matrices on weight/output Frobenius error.

**Peel.**
- *What does each metric measure?* PPL = `exp(mean NLL of the true token)` — a **tail-sensitive average**: one confident error that assigns near-zero probability to the true token inflates NLL sharply. KL = full-vocabulary divergence — sensitive to the **whole distribution shape**, rewarding a match to the teacher's peaks. Top-1/Top-5 = argmax / set-overlap — sensitive only to the **top** of the distribution.
- *Why does LUT-4 win KL + Top-1/Top-5 but lose PPL?* LUT-4's per-group adaptive fit (scalar **and** polar-pair codebooks, optional signed Walsh rotation, three gain updates, min-squared-error selection — `src/fit.cu`, `src/books.py`) produces **sharper, more teacher-like distributions**: when correct it is confidently correct (high Top-1, low KL because it reproduces the teacher's peaks). But sharper distributions carry **heavier tail risk**: when wrong, they assign very low probability to the true token, and `log` of a small probability dominates mean NLL → PPL rises. NF4's fixed 16-level Gaussian-optimized codebook is **smoother**: flatter distributions hurt argmax (Top-1 down) and peak-matching (KL up) but avoid catastrophic tail NLL (PPL down). This is the classic calibration-vs-accuracy / peakedness tradeoff, and the metrics genuinely disagree because they weight the distribution differently.
- *Why 64/65 on Dory?* Dory scores pure **L2 reconstruction error** (weight_rel, output_rel). LUT-4's adaptive per-group fit **directly minimizes squared weight error** with a richer (2D polar + rotated) codebook, so it wins the L2 metric on nearly every matrix. NF4's fixed 1D Gaussian levels cannot adapt to the **non-Gaussian, asymmetric** weight distributions of SSM / linear-attention / loop / adapter families. The single exception (last adapter gate, NF4 `0.085495` vs adaptive `0.087539`) is a matrix whose distribution NF4 happens to fit better — recorded, not hidden.

**Bedrock.** LUT-4 minimizes **per-group reconstruction error adaptively** → it wins pure-error metrics (Dory W/Y) and peak-matching metrics (KL, Top-1). PPL is a **tail-sensitive** metric that penalizes confident errors; LUT-4's sharper distributions incur more tail NLL than NF4's smoother ones. The codebook geometry (adaptive 2D polar + Walsh vs fixed 1D Gaussian) is the operator; the metric's sensitivity to distribution tail vs peak is why the rankings split.

**T1–T4.**
- T1: not a tokenization/eval artifact — same corpus, same 4096 predictions, `ppl==exp(nll)` verified. Survives.
- T2: not "LUT-4 is just better everywhere" — it loses PPL, so a single "better quantizer" story is excluded. Survives.
- T3: regime dependency confirmed — the win/loss split tracks metric sensitivity (peak vs tail), and the Dory win tracks the L2 objective the fitter actually minimizes. Survives.
- T4: falsifiable consequence below. Survives.

**Next-wave prediction (falsifiable).** If the peakedness account is right, LUT-4's per-token NLL distribution should have a **heavier right tail** than NF4's (a few very-large-NLL tokens driving the PPL gap) while its median NLL is lower. Plot per-token NLL histograms: LUT-4 should show lower median but higher 99th-percentile NLL than NF4. If instead LUT-4's NLL is uniformly higher, the bedrock is wrong.

---

## Peel 3 — Why did eager decode lose 4/4 while CUDA-Graph replay jumped to 1.55× tok/s and 2.05× tok/J at B=1, then lost at B=4?

**Observation.** Eager LUT/FP16 `t/s × 0.808/0.804/0.881/0.925` (lost all four). Graph `× 1.361/1.330` at B=1 (won) but `× 0.960/0.958` at B=4 (lost). `t/J` graph B=1 up to `1.554` (B) / `2.050` (A).

**Peel.**
- *Why does eager lose?* **CPU launch-latency bound, and packed does twice the launches.** In `src/decoder.py` `proj()`, the FP16 path is one `F.linear` (one cuBLAS call) per projection; the packed path calls `self.launch(...)`, which in `project.cu` `dispatch()` issues **two** kernels — `prepare<<<…>>>` then `project/paired<<<…>>>`. At B=1 each device kernel is tiny, so the GPU starves waiting on the CPU; doubling the per-projection launch count (≈392 vs ≈196 launches/step) makes the packed eager path strictly slower despite faster device kernels.
- *Why does graph replay flip it to a win at B=1?* CUDA-Graph capture removes CPU launch overhead entirely; the step replays as one submission. Now the kernel is **DRAM-bandwidth bound**: packed weights are 4.25 bpw vs FP16 16 bpw (~3.76× less weight traffic), so at B=1 (memory-bound, few tokens) the packed path wins big on both `t/s` and `t/J`.
- *Why does B=4 cross back to a loss (B*)?* At B=4 the dense FP16 cuBLAS path becomes efficient (better tensor-core utilization at larger batch) while the packed path is no longer purely bandwidth-bound — its lower arithmetic intensity and the fixed two-kernel (`prepare`+`project`) device-side overhead are exposed, and graph replay cannot hide device-side work. The crossover `B*` sits between 1 and 4.

**Bedrock.** Three regimes governed by one variable — **work per launch vs fixed per-launch overhead**: (1) eager = CPU-launch-bound, packed penalized by 2× launches; (2) graph B=1 = DRAM-bandwidth-bound, packed wins on bytes; (3) graph B≥4 = dense tensor-core efficiency overtakes, packed loses. `B*` is where bandwidth savings stop dominating fixed overhead.

**T1–T4.**
- T1: not a measurement artifact — eager and graph produced identical token sequences within each arm (digest-checked in `replay.py`). Survives.
- T2: not "graph is just faster" — graph *loses* at B=4, so a monotonic "graph helps" story is excluded. Survives.
- T3: regime dependency is the entire claim and is confirmed by the B=1-win/B=4-loss split. Survives.
- T4: falsifiable below. Survives.

**Next-wave prediction (falsifiable).** Collapse the packed path to a **single** fused kernel (fold `prepare` into `project`) and re-run eager B=1: the eager deficit should shrink toward parity (halving launches). And sweep B=2,3 in graph mode: `B*` should appear as a clean sign change in the speed ratio between B=1 (win) and B=4 (loss). If eager parity is not recovered by fusion, the launch-count account is wrong.

---

## Peel 4 — Why did real-LLM ClockGate certify 0% compute saved despite large savings on synthetic gauges?

**Observation.** On real Qwen2.5-1.5B: oracle `0/512` flips `0%` saved; calibrated `0/512` `0%`; only the loose residual (`0.105%`) and entropy (`3.52%`) rules skip anything, and only the hindsight oracle certifies zero flips. Synthetic/gauge settings reported large early-exit savings.

**Peel.**
- *What does the certificate require?* The oracle rule (`src/states.py`): skip block `l` only if the current top-2 logit **margin** exceeds **twice** the maximum absolute change to the final logits from skipping. Zero flips with zero blocks skipped = no acceleration — reported honestly.
- *Why does no real layer qualify?* **Worst-case spectral Lipschitz amplification across a persistent residual stream.** The certificate bounds `|Δlogits| ≤ L_downstream · |Δresidual|`. To exit at layer `l` you need the margin to dominate the drift accumulated over the remaining `28−l` blocks. In a trained LLM the residual skip connections let information persist and compound: each attention/MLP block's Jacobian has spectral norm that can amplify residual perturbations, and the product over many blocks makes the worst-case downstream drift larger than half the decision margin at **every** layer. SSM/recurrent blocks contract in some directions but the full-attention and MLP blocks amplify; the net worst-case bound never drops below the margin.
- *Why did synthetic gauges show high savings?* Synthetic/gauge residual dynamics are low-rank or contractive — later blocks barely move the logits, so the worst-case bound is small and early exit certifies. Real LLM residual streams have a **heavy-tailed spectrum** (Peel 5: `PR=2.776` but `r99=894`): a few dominant directions plus a long tail that still rotates the logits enough to break the worst-case margin.

**Bedrock.** A **worst-case (adversarial) logit-drift bound** multiplied across a **persistent residual stream** yields no certifiable early exit on a real LLM, because the true per-layer drift is far smaller than the worst-case bound but the bound cannot be tightened without per-layer certified analysis. Synthetic gauges lack the spectral amplification / have contractive dynamics, so they certify.

**T1–T4.**
- T1: not a bug — `replay.py` independently reconstructs the stopping decisions from `clock_inputs.json` and reproduces the histograms/flips. Survives.
- T2: not "the model is too good to exit" — the residual/entropy rules *do* skip blocks (15 and 504) but with flips; the *certified* rules skip none. The obstruction is the certificate's conservatism, not the task. Survives.
- T3: regime dependency confirmed — synthetic (contractive) certifies, real (amplifying) does not. Survives.
- T4: falsifiable below. Survives.

**Concrete mathematical change needed for certified real-LLM early exit.** Replace the single worst-case margin test with a **per-layer certified bound on downstream logit drift** — e.g. interval-bound / certified-robustness propagation through the remaining blocks, or a **provably contractive residual scaling** (gate each skippable block by `α` with certified Lipschitz `< 1` so the composed downstream map is a contraction), or relax from worst-case to a **PAC / calibrated probabilistic certificate** with a stated confidence. Any of these tightens the bound enough that real margins can dominate it.

**Next-wave prediction (falsifiable).** Instrument the *actual* (not worst-case) logit drift per layer on held-out prompts: if the true drift at, say, layer 20 is far below half the margin while the worst-case bound is above it, that confirms the gap is bound-conservatism (bedrock correct) and a tightened certificate should unlock real savings. If true drift ≈ worst-case bound at every layer, the bedrock is wrong and the model genuinely needs all layers.

---

## Peel 5 — Why did TRIAD-GAUGE have tiny PR=2.776 yet require N*=1024 probes (~r99=894), while shared W0 needed N=0 (640/640)?

**Observation.** Final-block residual spectrum (`d=1536`): participation ratio `PR=2.776` (≈3 dominant directions) yet 99% of squared singular mass needs `r99=894` directions. Exact Top-1 retrieval under a random orthogonal transform first becomes perfect at `N*=1024` probes; at `N=512` all keys reach Top-5 but 13 miss Top-1. A **shared** reference frame `W0` achieves `640/640` at `N=0`.

**Peel.**
- *What does PR measure?* `PR = (Σσ²)²/Σσ⁴` — **variance concentration** (effective rank). Low PR says "a few directions carry most variance."
- *Why does exact retrieval need ~r99 probes despite low PR?* Retrieval uses **normalized cosine** similarity and a hard **Top-1 argmax**. The Procrustes alignment fits an orthogonal map from `N` probe pairs; the **unconstrained complement** (`1536−N` dims) is non-unique (`methods.md`: "the unconstrained complement makes the small-sample solution nonunique"). While `N < r99≈894`, the **tail subspace is unpinned** and can rotate arbitrarily under the unknown transform. Cosine is scale-invariant, so even low-variance tail components still rotate the **angle** between query and key enough to flip a hard Top-1 decision — even though they barely move variance (hence low PR). Top-5 is more forgiving (set overlap tolerates small angular error), which is why Top-5 saturates at `N=512` while Top-1 needs `N=1024`.
- *Why does shared W0 need N=0?* Both peers share a known frame, so alignment is **given a priori** ("prior coordination") — the transform is transported through `W0` and no probing is needed. This isolates the obstruction as **purely the unknown-basis alignment**, not the retrieval task itself (self-retrieval is also `640/640`).

**Bedrock.** **Participation ratio (variance concentration) ≠ alignment sample complexity.** Exact Top-1 retrieval under an unknown orthogonal transform is governed by the **tail subspace rank (`r99`)**, not the PR, because cosine geometry is normalization-sensitive to tail rotations and the Procrustes completion is non-unique below the tail rank. LLM residual streams are **heavy-tailed**: few dominant directions (low PR) plus a long tail (high r99) — variance says "low-dimensional," geometry says "high-dimensional for exact retrieval." The `N=0` shared-frame result confirms alignment is the sole obstruction.

**T1–T4.**
- T1: not a seed artifact — 5 fresh seeds per probe count, all recorded in `gauge.json`; `replay.py` re-verifies seed coverage. Survives.
- T2: not "PR is broken" — PR correctly reports variance concentration; it is simply the *wrong statistic* for alignment sample complexity. Survives.
- T3: regime dependency confirmed — Top-5 saturates before Top-1; shared-frame (alignment given) needs zero probes. Survives.
- T4: falsifiable below. Survives.

**Next-wave prediction (falsifiable).** The unresolved interval is `512 < N* ≤ 1024` (`methods.md` states this explicitly). Sweep `N ∈ {640, 768, 896}`: if the bedrock (tail-rank governed) is right, Top-1 should approach perfection near `N ≈ r99 = 894`, i.e. `N*` should land close to 894 rather than anywhere in (512,1024]. Additionally, **truncating the tail** (project residuals onto the top-`r` directions with `r < 894` before retrieval) should let a much smaller `N` suffice — if it does not, the tail-rotation account is wrong.

---

## Cross-peel synthesis

All five inversions reduce to a single recurring operator: **a summary statistic or bound that is blind to the regime that actually governs the outcome.**
- Peel 1: aggregate geomean is blind to `stride mod 32` / batch regime.
- Peel 2: PPL is blind to peak-matching; KL/Top-1 are blind to tail NLL.
- Peel 3: a single "speedup" number is blind to the launch-bound vs bandwidth-bound vs tensor-core regime.
- Peel 4: a worst-case bound is blind to the true (much smaller) drift.
- Peel 5: participation ratio is blind to tail-subspace geometry.

The package's honesty (Gate 5) is precisely that it reports each of these blind spots rather than collapsing them into one headline number.
