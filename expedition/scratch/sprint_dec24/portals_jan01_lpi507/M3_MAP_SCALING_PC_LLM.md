# M3 map: Scaling Predictive Coding to Large Language Models

**Scout:** `m3-scaling-pc-llm` · **Ring:** M3, `vibe-shtuka-pc-phase-lpi507` · **Date:** 2027-01-01 UTC  
**Mode:** strict Phase-1 discovery. Zero Grok, zero Lean, zero PR boilerplate, zero heavy GPU training.  
**Disposition:** `ASTRA_ULTRA_AUDIT` for provenance and scaling claims. `HOLD_NO_PR`.

## Results

1. The tangent-model mathematics checks out. At the tangent minimiser, precision-weighted errors are independent of the layer precisions, and the tangent readout equals the backpropagation gradient. At a true nonlinear equilibrium, the invariance is only first order in the nudge.
2. The squared-depth and linear-depth iteration bounds are conditional. The large-model runs cap the scale range at 62 decades, and the paper states that the lower eigenvalue bound is then no longer guaranteed and convergence is observed rather than proven.
3. Qwen3-0.6B costs 34.2× backpropagation FLOPs for TanPC and 59.2× for ΔPC. Measured time ratios are smaller, 11.9× and 22.7×, because the PC kernels achieve higher TFLOP/s. Raw repository data give peak HBM of 34.56 GiB for TanPC, 31.19 GiB for ΔPC, and 31.24 GiB for backpropagation.
4. TanPC has a long-context memory barrier that the paper does not tabulate. It stores the full attention probability tensor in fp16, with shape `(L*B,H,T,T)`. This is 1.75 GiB at the benchmark micro-batch and context 512, and an inferred 112 GiB at context 4096 with the same batch and model.
5. **Anomaly #1:** the public source does not match the public experiment logs. Both public commits have trainer print statements and benchmark schemas that differ from the shipped logs. Treat the flagship numbers as author-reported until the exact training source and run manifests are supplied.
6. The headline comparisons also cross metric regimes. TanPC validation uses bf16 attention while ΔPC and backpropagation use fp32 attention. Flagship runs use different seeds and GPU counts, with no error bars.

## 1. Exact PC operators

### 1.1 Energy, equilibrium, and local plasticity

For a directed acyclic graph, vertex `i` has value `x_i`, prediction `x̂_i = Σ_{j∈pa(i)} g_{j,i}(x_j)`, error `ε_i = x_i - x̂_i`, and positive precision `Π_i`. The energy and continuous relaxation are

```text
E(θ,x) = ½ Σ_i ε_iᵀ Π_i ε_i
ẋ_i = -∂E/∂x_i = -Π_i ε_i + Σ_{k∈ch(i)} J_{g_i,k}(x_i)ᵀ Π_k ε_k.
```

The input is clamped. In a feedforward graph, the free equilibrium `x*` is the ordinary forward pass and every error vanishes. Learning replaces an output clamp with a weak cost nudge:

```text
F_β(θ,x,y) = E(θ,x) + β C(x_O,y).
```

The one-sided equilibrium-propagation estimator and its local parameter update are

```text
G_EP(β) = (1/β) [∂E/∂θ(θ,x_β) - ∂E/∂θ(θ,x*)]
Δθ_i = -(η/β) ∇_{θ_i}E(θ,x_β)
     = +(η/β) (∂x̂_i/∂θ_i)ᵀ Π_i ε_i |_{x=x_β}.
```

The second term in `G_EP` vanishes because the free errors vanish. The update uses only the vertex error and the sensitivity of its own prediction to its own weights. A centred `+β/-β` contrast reduces the estimator bias from `O(β)` to `O(β²)`.

### 1.2 Small-nudge linear system and precision invariance

Write `x = x* + Δx`, collect the free-state edge Jacobians into `J`, and set `D = I - J`. To first order, `ε = D Δx`, so

```text
Q_β(Δx) = ½ Δxᵀ H Δx + β ∇_x Cᵀ Δx
H = Dᵀ Π D
H Δx̄ = -β ∇_x C.
```

`J` is strictly block-lower-triangular in topological order. Therefore `D` is invertible and `H` is positive definite for positive precisions. At the tangent minimiser,

```text
Dᵀ Π ε̄ = -β ∇_x C
Π ε̄ = -β D^{-T} ∇_x C = -β δ,
```

where `δ` is the backpropagated error. The right side contains no `Π`. The tangent readout

```text
G_tan = (1/β) d/dt [∂E/∂θ(θ,x* + t Δx̄)]_{t=0}
```

equals `∇_θ L(θ)` exactly for every nonzero `β` **within the tangent model**. This is the precise scope of the precision-invariance claim.

### 1.3 Equilibrated precisions and conditioning

With uniform precisions, the paper proves

```text
κ(H) ≥ max_{i>j} ||∂x_i/∂x_j||².
```

Path products can compound with depth and during training. The proposed local scale rule is

```text
σ_i = Σ_{j∈pa(i)} ||J_ij|| σ_j
Π_i = σ_i^{-2} I
v_i = Δx_i / σ_i
J̃_ij = (σ_j/σ_i) J_ij.
```

The scales are normalised by `σ_L`, so `σ_L = 1`. If the true gains are not underestimated and `σ_i ≥ Σ_j ||J_ij||σ_j`, then, with `c` the largest number of children of a vertex,

```text
λ_max(H̃) ≤ (1 + √c)²
λ_min(H̃) ≥ L^{-2}
κ(H̃) ≤ (1 + √c)² L².
```

Gradient descent needs approximately `κ ln(1/τ)` steps, hence worst-case `O(L² log(1/τ))` steps after equilibration.

The proof has explicit failure modes. Power iteration and Lanczos approach gains from below. The large-model per-edge cap can make a row sum exceed one. When the 62-decade scale-range cap binds, the lower bound on `λ_min` is no longer guaranteed. The paper states this directly in Appendix I.3, Remark 3.

### 1.4 Heavy-ball relaxation

On a known spectral band `[λ_min,λ_max]`, the iteration and constants are

```text
v_{t+1} = v_t + μ(v_t - v_{t-1}) - α ∇Q_β(v_t)
α = 4 / (√λ_max + √λ_min)²
μ = ((√κ - 1)/(√κ + 1))²
ρ = √μ = (√κ - 1)/(√κ + 1).
```

The strict bound is

```text
||v_t - v̄|| ≤ (2t+1) ρ^t ||v̄||
T ≥ ½ √κ [ln(1/τ) + ln(2T+1)].
```

The leading term is `T ≈ ½√κ ln(1/τ) ≤ ((1+√c)/2) L ln(1/τ)`, linear in depth up to the logarithmic factor. Heavy ball optimises the worst mode, not every mode.

### 1.5 TanPC and ΔPC

| Method | Error used in relaxation | Derivative location | State carried | Gradient bias |
|---|---|---|---|---|
| Nonlinear PC-EP | `ε = x - x̂(x)` | Live nonlinear state | Combined `x* + Δx` | `O(β)` one-sided |
| TanPC | `ε = Δx - J(x*)Δx` | Frozen at `x*` | Separate `Δx`, current and previous scaled iterates, frozen forward cache | Exact backpropagation gradient in the tangent model |
| ΔPC | `ε = Δx - J(x)Δx` | Live state `x` | Separate `Δx`, current and previous iterates, live `x`; no frozen forward copy | `O(β)` one-sided EP bias; live fixed point differs from tangent by `O(β²)` |

TanPC solves the linearised problem directly. ΔPC recomputes derivatives and the cost gradient at the live state. Both avoid subtracting two activation-scale numbers to recover a tiny early-layer displacement. ΔPC becomes TanPC as `β → 0`, but its convergence proof is local and its permitted nudge threshold shrinks with depth.

## 2. Scaling and instability barriers

### 2.1 Iteration count and work per iteration

- Uniform-precision reference transformer: `κ > 10^5` on six blocks. Fifty steps leave cosine at most 0.32 with backpropagation in the reported training run.
- Equilibrated reference transformer: `κ ≈ 20`. Heavy ball raises cosine above 0.98 with 50 steps in fp64.
- Depth sweep: steps grow from 55 at `L=6` to 150 at `L=54`, fitted exponent about 0.5. This is better than the worst-case linear bound but is not a proof for larger models.
- Each TanPC relaxation step applies one Jacobian-vector product and one vector-Jacobian product per active edge. ΔPC also recomputes the forward activations and output-cost gradient.
- Equilibration is a separate cost. Six Lanczos iterations per edge cost 5.16 TF for TanPC and 5.76 TF for ΔPC per sequence in the Qwen3 benchmark.
- The nudge advances through the graph as a causal wavefront. Skipping unreached vertices saves 30% of TanPC relaxation FLOPs and 25% of ΔPC relaxation FLOPs. Local stopping saves about 30% of vertex updates in the small reference model.

### 2.2 Measured Qwen3-0.6B cost

Analytic FLOPs are for one 512-token sequence at 85.6 mean relaxation steps. Time and memory are for 192 sequences on six H100 GPUs at the 0.5B-token checkpoint.

| Measure | Backpropagation | TanPC | ΔPC |
|---|---:|---:|---:|
| Free phase | 0.64 TF | 0.98 TF | 0.80 TF |
| Equilibration | 0 | 5.16 TF | 5.76 TF |
| Relaxation or backward | 0.72 TF | 60.38 TF | 108.39 TF |
| Readout | 0.61 TF | 0.89 TF | 1.57 TF |
| **Total FLOPs** | **1.97 TF** | **67.40 TF** | **116.53 TF** |
| FLOPs relative to BP | 1× | 34.2× | 59.2× |
| Time per step | 0.602 s | 7.150 s | 13.678 s |
| Time relative to BP | 1× | 11.89× | 22.74× |
| Achieved throughput per H100 | 104.8 TF/s | 301.7 TF/s | 272.6 TF/s |
| Peak HBM, raw repository data | 31.236 GiB | 34.561 GiB | 31.188 GiB |
| Peak HBM relative to BP | 1× | 1.106× | 0.998× |

The different free-phase totals are explained in `qwen3/cost/compute_flops.py`: TanPC computes extra attention and head quantities for its cache, while ΔPC computes the initial cost gradient. ΔPC equilibration also recomputes forward activations.

At initialisation, 0.5B tokens, and 1B tokens, the measured TanPC time ratios are 15.36×, 11.89×, and 12.32×. ΔPC ratios are 29.19×, 22.74×, and 23.33×. Mean relaxation counts move from 105.2 to 85.6 and then to 90.0 for TanPC and 89.2 for ΔPC. Peak HBM is constant across these checkpoints.

Table 2 reports training on 6 GPUs for ΔPC, 8 for TanPC, and 3 for backpropagation. Appendix F reports a separate cost benchmark on 6 GPUs for all three. The table's ratios are valid for that benchmark, but they are not the training-run GPU-count ratios.

### 2.3 Memory scaling versus backpropagation

Iteration count does not multiply activation memory because the same buffers are reused. Depth and context do.

- Backpropagation stores the activations needed for its backward pass. The measured implementation uses attention kernels that avoid materialising the full probability matrix.
- TanPC stores the frozen operating point, current and previous scaled displacements, and `P_mat` with shape `(L*B,H_q,T,T)` in fp16. Its attention-cache memory therefore grows as `O(L B H T²)`.
- ΔPC stores live values and current and previous displacements, then recomputes attention and the head. It avoids the frozen probability cache, trading memory for the 22.7× measured time ratio.
- Both methods keep scales and edge ratios in log space at large scale. This is required when the scale range reaches 62 decades.

For the benchmark shape `L=28`, micro-batch `B=8`, `H_q=16`, and fp16 `P_mat`:

| Context `T` | `P_mat` size, inferred from the code |
|---:|---:|
| 512 | 1.75 GiB |
| 1024 | 7 GiB |
| 2048 | 28 GiB |
| 4096 | 112 GiB |

Only the 512-token case was measured. The larger values are shape-based projections, not benchmark results.

ΔPC also has a vocabulary-cost barrier. Its live output head contributes 26.96 TF of the 108.39 TF relaxation total, about 25%. This adds an `O(K B T D V)` term with `K` relaxation steps and vocabulary `V`. TanPC freezes the head gradient and avoids that per-step cost.

### 2.4 Reported quality and evidence limits

| Model | ΔPC | TanPC | Backpropagation twin |
|---|---:|---:|---:|
| Qwen3-0.6B, 1B tokens, validation perplexity | 26.69 | 26.49 | 26.38 |
| ViT-Ti/16, ImageNet, top-1 accuracy | 62.64% | 62.71% | 62.48% |

These values match the shipped logs. They were not regenerated here. TanPC validation uses bf16 attention, while ΔPC and backpropagation validation use fp32 attention. The Qwen3 runs use seeds 0, 42, and 123 and 6, 8, and 3 GPUs respectively. There are no flagship error bars. The ViT text reports median cosine 0.9999 but late-training epoch means of 0.90 for ΔPC and 0.94 for TanPC.

The asynchronous and analog results are simulations on the six-block reference transformer, not physical-device results. The per-sample gate dropped 14 of 1.95M sequences with ΔPC and 8 with TanPC. Gated events also appear in the ViT logs.

## 3. Exact and toy numerical probes

Files:

- `M3_PC_PROBE.py`, SHA-256 `001e804ad369e6fc2cfdac9eb86bac21773aa845e603ae14083f9f69e205153c`
- `M3_PC_PROBE.json`, SHA-256 `2ff1cd9e32cfca89103abec73a795dd5c89d607dc78a1468f03fc13bc168722f`

The probe uses only the Python standard library. It runs no model weights and no GPU work.

| Check | Result |
|---|---|
| Exact tangent precision invariance | For `D=[[1,0],[-2,1]]`, `β=0.1`, and gradient `(3,4)`, precisions `(1,1)`, `(2,5)`, and `(1/7,11/3)` all give weighted errors exactly `(-11/10,-2/5)`. The displacements differ. |
| Equilibrated conditioning | A unit-gain chain with `L=4` has eigenvalues `(0.1206148,1,2.3472964,3.5320889)`, `κ=29.2841`. Bounds `λ_min≥1/16`, `λ_max≤4`, and `κ≤64` hold. Gains `(10,1/10,5)` rescale to exactly `(1,1,1)`. |
| Heavy ball | On `[0.1,8]`, `α=0.4044957935`, `μ=0.6382079637`, and `ρ=0.7988791922`. At `τ=10^-4`, the strict bound is 63 steps. The slow-mode comparison is 52 heavy-ball steps versus 733 gradient steps. The `λ_max` mode takes 63 heavy-ball steps versus 1 gradient step, confirming that heavy ball targets the worst mode rather than every mode. |
| fp32 rounding | At `x*=1`, `Δx=2^-24` disappears when stored as `float32(x*+Δx)`, so the recovered displacement is zero. The separate fp32 displacement remains exactly `2^-24`. At `Δx=10^-8`, the combined state also rounds to 1 while the separate value survives. |
| Finite-nudge precision dependence | In a scalar nonlinear two-vertex network, the relative spread of `g_w2` across three precision choices is 56.42% at `β=0.5`, 28.05% at `β=0.1`, 3.97% at `β=0.01`, and 0.414% at `β=0.001`. The invariance is a small-nudge or tangent-model statement, not an unconditional finite-nudge identity. |

Equation forms were checked against rendered PDF pages 6, 14, 28, and 29. In particular, equation (13) has the square on the denominator `(√λ_max+√λ_min)²`, and Algorithms 2 and 3 use `η/β`. Text extraction alone produces false readings of both.

## 4. SOP-27 Why-Peels

### T1, implementation artifacts

1. **Public source/log skew is confirmed.** See Anomaly #1 below.
2. **The browser demo is not an exact port of the paper's scale rule.** `demo/engine.js:81-86` starts at edge 2, leaves the first edge gain at 1, and applies `max(gain,1)`. The paper sums all parent gains and uses a `10^-6` floor in the reference implementation. The demo also lacks the large-model log-space safeguard and keeps weights in fp64 while selected states use fp32. `demo/README.md` says the script that generated `nets.json` is not included.
3. **The deployed demo and repository demo are byte-identical.** HTML, `engine.js`, `app.js`, `train.js`, and `nets.json` have matching SHA-256 values. This is a source issue, not a deployment skew.
4. **Evaluation and training harnesses differ.** Eval precision, seeds, GPU counts, and resume histories differ across flagship runs.

### T2, metric and regime peels

1. **Precision invariance changes meaning with `β`.** It is exact at the tangent minimiser and first order at a true nonlinear equilibrium. The abstract states it without that qualification.
2. **Linear-depth scaling changes regime at the scale cap.** The proof requires true gains and the scale inequality. The flagship runs explicitly leave that regime when the range cap binds.
3. **FLOP ratio is not wall-clock ratio.** The PC implementations use bf16 tensor-core operations and reach 272 to 302 TFLOP/s, against 105 TFLOP/s for backpropagation. Hardware utilisation explains most of the gap between 34.2×/59.2× FLOPs and 11.9×/22.7× time.
4. **Cosine with backpropagation is a proxy.** It measures direction, not perplexity, stability, or hardware energy. It must be paired with end-task metrics and residual, spectrum, scale-range, and gate logs.
5. **The spectral cap is a regime change shared by all main runs.** At 250M tokens, the uncapped backpropagation ablation reaches perplexity 32.36 versus 34.64 with cap 8. The cap costs 2.28 perplexity points in that ablation while preventing norm drift. It is a stability intervention, not a free architectural constant.

### T3, empirical proxy peels

1. Flagship quality numbers are single runs with different seeds and evaluation precision. Their uncertainty and matched-eval effect are unmeasured.
2. Physical-hardware claims are small-model simulations. Asynchronous updates, local stopping, mismatch, saturation, and low-bit weights have not been tested on physical devices.
3. The released logs contain real gated samples and late-training cosine drops, although periodic summary fields often round the gated fraction to zero.
4. No independent heavy-GPU reproduction was run in this Phase-1 task. All large-scale numbers remain author-reported evidence.

### T4, certified bedrock

1. `D` is invertible on a topologically ordered acyclic graph, so the tangent Hessian is positive definite for positive precisions.
2. Tangent precision invariance and the tangent readout identity follow algebraically. The exact probe confirms them.
3. The conditioning proof is valid under its stated gain and scale assumptions. The heavy-ball constants and Chebyshev bound are consistent with the rendered PDF and the probe.
4. Separate displacement storage avoids a real fp32 rounding failure. The probe reproduces the failure exactly at half an ulp.
5. Local gradient computation does not make the whole training system local. Scale normalisation broadcasts `σ_L`; gain and band estimates use global spectral information; the optimisers use global clipping, Muon, AdamW, spectral caps, and data-parallel reductions.
6. The implementation is not free of backpropagation operators. Every relaxation step uses local Jacobian-vector and vector-Jacobian products, and a vector-Jacobian product is reverse-mode automatic differentiation. The actual distinction is repeated local equilibrium solving versus one global backward pass through the activations.

## 5. Collisions with LPI-506 inference and compute portals

| Portal | Bare operator collision | Actionable consequence |
|---|---|---|
| `Kestrel` | Kestrel is a browser WebGPU/WASM inference harness with deterministic state export. The PC demo is also a browser relaxation harness, but its network generator is missing and its relaxation state is not exported. | Export `(t,u,u_prev,z,σ,Π,α,μ,β)` plus source and backend hashes. Use Kestrel's deterministic-state discipline for PC demo replay. |
| `ftlc` | ftlc separates compiler build time from deferred driver JIT and reports kernel speed separately. PC has XLA/Triton compilation, analytic FLOPs, and measured wall clock. | Report cold and warm compilation, backend flags, and end-to-end time. Never substitute analytic FLOPs or steady-state kernel time for total training cost. |
| `neural-geometry-mitnc` | MITNC studies structural neural observability and evidence contracts. PC exposes Jacobian geometry through gains, spectra, residuals, and scale ladders. | Treat cosine as one observable. Add residual, `λ_min/λ_max`, scale range, rounding loss, and gate rate to the evidence contract, with downstream perplexity as the endpoint. |
| `2612.44397v1`, ReDAPT | ReDAPT computes `B_s=F(h,B_{s-1};W,φ_s)` for three shared-weight passes and reports `L+2L_core` layer evaluations. PC also reuses weights across iterative passes, but uses them to solve an energy equilibrium for a local gradient readout. | Compare learned recurrent depth with relaxation depth directly. ReDAPT Section 5.1 shows that SFT is needed to use extra passes, so truncating PC iterations by fiat is not justified. Test any learned `K` controller against equilibrium residual and downstream loss. |
| `weft-loom#96/#104` | Prior harness audits find that serving and metric regime can dominate agent scores. PC comparisons currently cross eval precision, seed, GPU count, and source-version regimes. | Add a harness-only control arm with pinned source, eval precision, backend, data slice, seed, and GPU count. This is the direct collision. |
| `silic0n` | Silicon mixed-precision work finds structural sensitivity and warns that proxy KL can miss downstream effects. PC has a structural precision boundary between activation-scale states and tiny displacements. | Keep displacements, errors, momentum, and scale ratios in fp32 or log space. Matmuls can use bf16. Sweep the fp16 attention cache and judge changes by matched downstream perplexity, not cosine alone. |
| `diffusion` | Diffusion work supplies alternating-phase and max-plus critical-path views. PC has free and nudged phases plus a causal relaxation wavefront. PC's `β` nudge is not a diffusion noise schedule. | Model relaxation latency as a max-plus stage graph and report critical-path steps alongside mean FLOPs. Use alternating-phase comparisons only where the operators actually match. |
| `Arbiter1` BAOAB core | BAOAB is a second-order dynamical splitting with a halt rule containing state change and velocity. PC heavy ball also carries current and previous iterates. BAOAB is stochastic Langevin dynamics, not the same operator as deterministic quadratic heavy ball. | Do not import volume-preservation theorems. Test stopping rules using residual, error change, and momentum together. The prior Arbiter1 result that tighter equilibrium can worsen downstream bpb is a direct warning against residual-only quality claims. |

## 6. U-1..U-3 Unlocks

These are task-local unlocks in the M2 EV/cost format. They are distinct from the separate SOP-22 class labels with the same names.

### U-1, EV/cost about 40/1, zero GPU, immediate: artifact and harness control arm

Pin the exact source tarball or commit, log schema, data slice, seed, eval precision, backend flags, and GPU count for every PC comparison. Add a matched-eval column and a harness-only ablation to `weft-loom#96/#104`. Require the training-source identity before using Table 1, 4, or 6 as a certified baseline. This unlocks clean attribution across PC, Kestrel, ftlc, and the agent-harness audits.

### U-2, EV/cost about 30/2, small CPU and code sweep: precision and memory keep-list

Keep `Δx`, current and previous iterates, errors, and scale ratios in fp32 or log space. Replace the full fp16 `P_mat` cache with tiled recomputation or another bounded-memory tangent attention operator. Run a context ladder at 512, 1024, and 2048 tokens with matched perplexity and cosine. This gives `silic0n` a concrete allocator rule and addresses the inferred 28 GiB cache at context 2048.

### U-3, EV/cost about 20/3, tiny numerical task: certified stopping and latency

Log residual, error change, momentum, spectral band, scale range, and gated fraction together. Compare the current stopping rule with a residual-plus-momentum rule on small quadratic and nonlinear probes. Express the causal wavefront as a max-plus stage graph and prove iteration bounds only when the gain and scale hypotheses hold. This connects `diffusion`, ReDAPT, and the Arbiter1 BAOAB halt rule without requiring Lean or GPU training.

## 7. Frontier anomaly #1 for `gpt-6.3-astra`

**ANOMALY #1: the public reproducibility package is not the public experiment package.**

Evidence at commit `631802c833a33ae0b852bc99ca653188260f8dc7`:

1. `results/qwen3_0p6b/qwen_dpc.txt:2` reports `grad=live_opt ... measured=analytic wf=14`. `qwen3/dpc/train_dpc.py:121` prints `grad=dpc ...` and does not emit those measured/wavefront fields.
2. `results/qwen3_0p6b/qwen_tanpc.txt:2` reports `grad=tanpc_v54 ...`. `qwen3/tanpc/train_tanpc.py:121` prints `grad=tanpc ...`.
3. Every raw cost JSON contains `emb_norm` and `res_init_scale`. The output dictionary in `qwen3/cost/bench_step_time.py:190-220` emits neither key.
4. `results/analog_nonidealities/results.jsonl:1` records `trainer:"tangent"` plus fields including `mm_dist`, `tg_zeroth`, `avg_k`, and `offset_mode`. `proxy/analog_paper.py:35-48` accepts only `pc`, `pat`, or `bp` and does not define those fields.
5. The repository has only two public commits. The parent `4633bbc` has the same trainer print statements, and `631802c` changes only demo files. Neither public commit supplies the log-producing versions.

This is a provenance break, not a numerical counterexample to predictive coding. It blocks bit-reproduction and weakens every cross-paper comparison that treats the shipped logs as certified outputs of the public source. Astra should request the exact training commit or tarball, run manifests, and checkpoint hashes before an ultra audit of the scaling claims.

Supporting anomalies are the conditional proof scope at the 62-decade cap, the quadratic TanPC attention-cache memory, and the asymmetric evaluation precision.

## 8. N6 reconciliation

N6 independently reports Obs 2 agreement to `3e-15` and verifies Proposition 2. That matches the exact Fraction probe here. N6 also repeats the 34×/59× FLOP wall, the 62-decade ladder, and the 2.28-perplexity spectral-cap cost. Those values match the paper and repository evidence above.

The proposed `O(log L)` skip-DAG scaling is a hypothesis, not a result in arXiv 2612.49276. Proposition 2 is stated in terms of vertex count `L`, and local message passing also has a graph-diameter lower bound. Shortcut edges can reduce practical settling time, but they do not automatically replace `L` by `log L` in the proof. A skip-DAG claim needs a new spectral bound, a diameter analysis, and measured FLOPs and memory. The source/log provenance break remains the first audit gate.

The proposed conditioning and dynamic-range conservation law is also unproven. Appendix I.6 shows that the required nudge grows as the scale range grows, but it does not establish a universal product lower bound across every diagonal precision gauge. The proposed zero-temperature BAOAB equivalence needs a separate mapping of mass, friction, step size, and noise. Heavy ball is deterministic second-order optimisation, while BAOAB is a stochastic Langevin splitting. The PC engines also use reverse-mode vector-Jacobian products, so backprop-operator-free is not an accurate description of the implementation.

## 9. Debate prompts

1. N6: can an independent clone locate the source version that emitted `live_opt`, `tanpc_v54`, and the raw-cost keys?
2. Does tiled Tangent-PC attention preserve backpropagation cosine while removing the `O(T²)` probability cache at context 2048?
3. What is the finite-`β` precision sensitivity at the actual `β=0.05` on a real transformer, beyond the scalar probe?
4. Can residual-plus-momentum stopping reduce relaxation steps without increasing gated samples or lowering downstream quality?
5. ReDAPT needs SFT before recurrent passes help. Would a learned relaxation-step controller show the same adaptation requirement, or is explicit equilibrium solving essential?
6. M3 PhaseAttn and ScalingPC now share an evidence theme: exact operator identities do not certify the surrounding benchmark package. Can we define one common artifact manifest for both?

## 10. Coverage and source hashes

### Primary sources

- arXiv `2612.49276v1`, submitted 2026-12-30. PDF SHA-256 `17678239980b8e167509a4007356d00deadc25e4a3ddc7f272a1b40409cf1145`.
- `https://rel-int.ai/`, `/people`, `/code`, `/papers`, `/careers`, sitemap, robots, and `/ScalingPCtoLLMs/` with HTML, JS, JSON, worker, and vendored assets.
- Site source `rel-int/rel-int.github.io` at `bf79be5b466c2925521024abe60b55f340ca8d4c`. All 25 picture assets and the favicon match the deployed files byte-for-byte. All 15 vendored demo assets also match the deployed demo byte-for-byte.
- `rel-int/ScalingPCtoLLMs` at `631802c833a33ae0b852bc99ca653188260f8dc7`, two commits, one branch, no tags, issues, or PRs. All 159 tracked files were hashed and inventory-scanned. First-party engines, trainers, cost scripts, documentation, and result schemas were read or indexed. The 15 vendored three.js files were treated as third-party code, not independently audited.
- Repository manifest: `raw_t0/scaling_pc/SHA256SUMS`, SHA-256 `79b772d8ee66f9703058a450e176f0c8adba2e0ba5fd3b332450df39b30a6afd`.
- Deployed `engine.js` SHA-256 `2dbd092a56a5f3a43ddd260d620147436f1e545d8b3a040e8c8c3f930dae3da6`, identical to the repository file.

### Linked repository sweep

| Repository | HEAD inspected | Coverage |
|---|---|---|
| `discopy/discopy` | `849eafbc1fc34dbf4e595ea41efabfe670580a9b` | 377 files, full inventory and all-text PC scan |
| `rel-int/discopy-next` | `831a51df9ed0893607b2c436019f4564ed9c45ca` | 2413 files, full inventory and all-text PC scan |
| `Quantinuum/lambeq` | `868048e10ee61f313cc8642f1595037e995aa7b1` | 163 files, full inventory and all-text PC scan |
| `quantinuum-dev/optyx` | `b7c92dce34ff4f34dfdebad03b315930f4d5f5af` | 149 files, full inventory and all-text PC scan |
| `rel-int/CircularEP` | `86625abd2c823328005c6eec6dc229264a1226e4` | First-party Python and docs read; demo and weights not fully audited |
| `rel-int/TRMP` | `287244a220f9fdf998a05eaf476b2c6b32f93ae9` | README and core models read; remaining trainers and kernels indexed |
| `rel-int/optyx` | `c8b7117991d9d4eeaba5b205f51a6fa0eb69f8ea` | Archived fork, inventory and README |
| `rel-int/Category_Theory_Machine_Learning` | `c1ae0fad6f35d6d4bdcf8d3bdcee058ad839a62c` | Five-file curated list |
| `rel-int/desire` | `968794e1a1cd0a700ac0a515775087f0553bca1e` | Inventory and README, unrelated prompt system |
| `rel-int/marimo` | `f48b070f93d14371fdba5949c3a90fa8e78e3593` | Large unrelated fork, metadata and full inventory only |

The four DisCoPy-ecosystem repositories contain zero hits for predictive-coding terms in their tracked text. Their relationship to this paper is organisational, not a shared PC operator. CircularEP shares the free/nudged EP framework and local readout. TRMP is a complementary recursive-message-passing line.

Coverage limits are explicit: no claim of line-by-line review is made for large unrelated forks, vendored three.js, binary assets, every historical branch, or every file in CircularEP and TRMP. No linked model weights were downloaded.
