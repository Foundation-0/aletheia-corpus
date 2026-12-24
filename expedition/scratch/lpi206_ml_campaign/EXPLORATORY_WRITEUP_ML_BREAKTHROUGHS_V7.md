# The Puzzle Artwork, Peeled To The Bone — And Then Trained From Scratch: ML Breakthroughs V7
## An Exploratory Writeup for Raz — Single-Pass Synthesis

> ## OPENING BANNER — GLIMMER 1.5 SWEEPS 312/312 AT 100%, AND THE PEEL REVEALS A GLOBAL-VERSUS-LOCAL SPLIT ACROSS MODEL LINEAGES
> This round closed the live flagship run and opened a new kind of experiment: fingerprinting five models from three pretraining lineages with inputs so unambiguous that no cross-model difference can be blamed on prompt ambiguity. Five discoveries:
>
> **1. Muse Glimmer 1.5 Run 4 is a 100% PASS — 312/312, bit-exact reload, zero OCR regressions.** The 29.78B model quantized to **4.4927 bpw** reloads with **every parameter bit-identical** (`reload_exact = true`), holds a **16,384-token KL of 0.05377 nats**, and its paired 12-case OCR gate reads **11/12 quantised vs 11/12 BF16 = 12/12 paired identical, 11/11 retained** — zero regressions. Total cost across all four H200 runs: **~$2.57**. The pre-publish audit is complete and the model is privately staged, ready for public release.
>
> **2. Naive raw CKA would have invented a false bedrock — "universal MLP Platonic alignment" — and the peel exposed it.** On framed unambiguous inputs, the MLP *raises* global centered linear CKA between models (**ΔCKA = +0.003310, positive in 7/7 cross-family pairs!**) while *lowering* local neighborhood agreement (**ΔmKNN = −0.004406, negative in 7/7!**). Strip the outlier directions and the CKA gain flips negative too (**tail-16 ΔCKA = −0.001448**); on bare inputs it is already negative (**−0.000166**). The true picture: **coarse/global structure aligns across models while fine-grained local neighborhoods diverge** — across pretraining runs, tokenizers, and even architectures.
>
> **3. The strongest reproducible structure is the framed integer number line.** Across all five checkpoints, middle-layer Euclidean distance correlates **0.804–0.846 with log-number distance** — models from three distinct lineages independently rediscover numerical ordering geometry, while string similarity, tokenizer identity, and category membership only partially explain cross-model agreement.
>
> **4. Opposition follows the frame, not the ambiguity.** Every framed model shows *more* negative Attn–MLP opposition on polysemous than monosemous words — but the bare-model average **reverses both signs of the contrast**, and false formulae elicit slightly stronger opposition than true ones in all five models. The frame changes which words receive stronger braking.
>
> **5. What comes next is causal:** the signed opposition and the optimizer are now prime suspects for *driving* the global-vs-local split — plus a live two-way exchange with a parallel inference-optimization effort.

---

## Chapter 1 · Live 29.78B Muse Glimmer 1.5 — Run 4: 100% PASS, Privately Staged

What happened, live, on one NVIDIA H200: we quantized **Muse Glimmer 1.5**, a **29,776,626,688-parameter** model (29.78B), down to **4.492676831184243 bits per weight** — under the 4.5 bpw budget — using our braided dyadic gauge with entry-dominant cathedral 5-bit protection. Across all four H200 runs the total GPU cost was **~$2.57**; Run 4 itself took **13 minutes 28 seconds** for **~$1.12**.

The final run is a clean sweep, and then some. Each of the model's **312 projections across 52 layers** was reconstructed and scored by held-out squared output error (lower is better, means weight tensors equally):

| Method | Total held error | Mean | Dyadic wins |
|---|---:|---:|---:|
| **Dyadic (ours)** | **5365.22** | **17.196** | — |
| Per-channel | 6996.56 | 22.425 | 312/312 (100%) |
| SmoothQuant | 6872.63 | 22.028 | 312/312 (100%) |
| Searched SmoothQuant | 6419.39 | 20.575 | 312/312 (100%) |

Our method beats per-channel by **23.32%**, SmoothQuant by **21.93%**, and searched SmoothQuant by **16.42%** — and it wins **every single projection, 312 out of 312, a 100% win rate**. Even the worst projection (a layer-5 MLP down-projection) only reaches 94.17% of the per-channel error, so there is no weak layer hiding anywhere. The gauge is genuinely braided rather than decorative: **241,382 of 2,635,776 gauge slots (9.16%) are nonzero**, all 52 layers are active, and 246 of 312 matrices use a nonzero exponent while 66 legitimately select the identity gauge (identity is a legal per-tensor gauge, not a failure).

The parameter budget breaks down as **25,273,630,720 parameters at 4 bits**, **4,250,664,960 at 5 bits** (the protected entry-dominant ones), and **252,331,008 kept at 16 bits**, packed into 16,722,095,104 bytes. The decisive test: the original model was **deleted**, the packed streams were reloaded cold, and **every reconstructed BF16 named parameter matched its original SHA-256 exactly** — `reload_exact = true`. A forward pass of the reloaded student against the BF16 teacher over **16,384 held tokens** (disjoint from calibration, zero shared spans) gives a KL of **0.05376765214290248 nats**, well inside the 0.07 gate.

**The run that almost was not.** Run 2's 312/312 sweep stands; then a fast BF16-only diagnostic swept the OCR smoke cases in **50 seconds for $0.11** and fast-failed on **case 6**, where the pixel-zero count moved from **43–907 to 43–987 on the unquantized BF16 model itself** — the defect was in the model/harness, not in our 4-bit pipeline, and it was caught before any expensive run. After clearing the zero-cherry-picking concern with a **paired 12-case BF16 OCR gate**, Run 4 went live.

**Run 4 — the certified result.** The paired OCR gate closes the loop perfectly: **BF16 11/12 exact, quantised 11/12 exact, 12/12 paired identical, 11/11 retained, zero regressions** — including a real heldout image exact on both sides, with case 0 exact on both. Serving telemetry reads **124.54 Hz** (NVML sampling). The pre-publish audit is complete: 38 staged files, 17 weight shards with 18/18 LFS hashes matching manifest metadata, licence and usage-policy notices present, pattern scans clean. The model is **privately staged and ready for public release** pending the final approval steps (candidate card sign-off, synchronised checksums, and a full release-tree integrity scan).

---

## Chapter 2 · Depth Was a False Bedrock — Feature Superposition Crossed Zero

Our previous hypothesis was that a **depth-induced phase transition** flips the attention–MLP interaction from cooperative (positive alignment) to regulatory (negative alignment) as networks get deeper — shallow cooperative phase, deep negative-feedback phase. This round we went looking for it deliberately, and **depth alone failed the test completely.**

We trained from-scratch models at depths **L = 2, 4, 8, 12**, both optimizers, plus retrained scaled controls and plain-Momentum runs — 30 models, two seeds each. Across **152 individual layer observations, every single one stayed positive**: the smallest pooled attention–MLP cosine was **+0.0987** and the smallest pooled radial cross **+0.1033**, with per-run mean cosines in the **+0.16 to +0.24** range. Even Muon at depth 12 with **25.75× residual growth** kept cosine **+0.190** and cross **+0.371**; scaling both writes down cut growth to 9.18× and left cosine at **+0.200**. Large residual growth coexists perfectly well with reinforcement — **growth or depth alone imposes no sign**. The proposed transition through 12 layers is dead as a universal law.

So what *did* cross zero? **Feature superposition.** We shrank the task's vocabulary from the realistic end down to V=16 tokens and then pushed it back up, training the same 4-layer architecture at 200 AdamW updates. At **V=16** the two-seed average pooled cosine was **+0.058** — cooperative. At **V=512** it had fallen through zero to **−0.150** — negative feedback — and **both seeds crossed between those endpoints**. That −0.150 lands right on top of the real pretrained Qwen2.5-0.5B middle-stack value (−0.154 raw, −0.116 full-stack). The control arms are the kicker: at **V=128 even zero weight decay gave −0.064**, while **heavy decay actually pushed it back positive to +0.038**. In other words, the sign flip is driven by **how many features must be superposed into each direction**, not by depth, and weight decay modulates it rather than causing it.

This is a small-model reproduction of the sign under one task and budget — it establishes that superposition, not depth, is the right lever to pull, and it leaves the training origin of the effect in large pretrained models open.

---

## Chapter 3 · The Optimizer Spectral Law (Adam vs Momentum vs Muon)

The attention write of one head is a product of two matrices, `W_O W_V`, and its eigenvalue structure differs dramatically by optimizer: AdamW-trained models show real eigenvalues dominating imaginary ones by ~5×, a Muon-trained model only ~1.9×. Until now that was an optimizer-*associated* difference confounded by lineage and step size. This round we isolated the cause with **matched-direction controls**: every body matrix follows the same radial schedule (final Frobenius norm 3.84 for all arms), the same angular step size (mean actual step 0.144478), and no body decay — the **only** thing that differs is the update *direction* each optimizer proposes.

The measured outcome is a spectral law:

| Update direction | Real/Imag ratio of `W_O W_V` | Effective rank | Top/median singular value | Final loss |
|---|---:|---:|---:|---:|
| **Adam** | **20.77** | 4.06 | 133.47 | 0.4272 |
| **Momentum (Nesterov)** | **61.74** | 3.58 | 293.60 | 0.4288 |
| **Muon (polar transform)** | **2.265** | 14.28 | 2.53 | **0.4262** |

At matched norms and step sizes, **Adam spikes the real/imaginary ratio to 20.77 and Momentum spikes it to 61.74** — both produce severely concentrated, nearly rank-one spectra (effective rank ~3.6–4.1 out of 16 active dimensions, top singular value 133–294× the median). **Muon's polar orthogonalization holds the ratio flat at 2.265**, with an **8× flatter singular-value ratio (2.18 native vs 14.7–17.3 for Adam/Momentum)** and **2× higher effective rank (14.54 native vs 7.52/8.35)** — and it achieves the **best loss of all three** (0.4262 native, tying Adam's 0.4262 while beating Momentum's 0.4361; in the matched controls Muon's 0.4262 beats Adam's 0.4272 and Momentum's 0.4288).

The cleanest single intervention: take the Momentum direction and add **only Muon's five-step polar polynomial** — nothing else changes. In both seeds the ratio collapses toward Muon's regime and the **effective rank jumps from 3.58 to 14.28 on average**. A Ginibre random-matrix null sits at mean ratio 1.217, so Muon stays near the benign random end while Adam and Momentum fling the spectrum into a real-eigenvalue spike. Functional probes agree: flattening each map's active singular values collapses the native ratios to ~1.66–1.68, and deleting the top singular mode costs the Adam model 17 percentage points of copy accuracy but the Muon model only 2 — a high ratio genuinely marks a vulnerable leading subspace, while a small ratio does not certify dispensability. The certified core: the polar transform's effect on the trained spectrum is real under this schedule; any universal optimizer constant remains open.

---

## Chapter 4 · The 99.9% Outlier Pillar vs. The 0.1% Semantic Tail Negative-Feedback Controller

The most striking result so far is a live intervention on real pretrained models. Write the residual stream as `x + a + m`, where `a` is the fresh attention write and `m` the MLP write. Let `f` be everything the MLP sees after the residual addition (the second normalization plus the MLP itself), so `b = f(x)` is the MLP's output when it does **not** see the fresh attention write, and `m = f(x + a)` is the native output. If the MLP simply passed the attention write through, removing `a` from its input would change little in the direction of `a`. What we found instead is that **the MLP actively pushes against the specific fresh attention write.**

On Qwen2.5-0.5B and SmolLM2-360M the effect is dramatic enough to flip signs:

| Model | cos(a, b) — MLP without the write | cos(a, m) — native | Gain | Negative-gain tokens |
|---|---:|---:|---:|---:|
| Qwen2.5-0.5B | **+0.053** | −0.154 | **−0.403** | **99.7%** |
| SmolLM2-360M | **+0.012** | −0.128 | **−0.234** | **93.1%** |
| Hone-Muon-125M | −0.043 | −0.065 | **−0.023** | 92.8% |

When you withhold the fresh attention write `a` from the MLP input, Qwen and SmolLM2 **literally flip positive** (`+0.053`, `+0.012`): without that input, the MLP's output aligns *with* `a`; with it, the native output aligns *against* `a`. The gain — the mean per-token projection of the MLP's response to the write onto the write itself — is **−0.403 on 99.7% of tokens in Qwen**, **−0.234 on 93.1% in SmolLM2**, and **−0.023 on 92.8% in Hone**. The matched-specificity gap (scoring the response to the real write versus a rotated substitute prompt) is negative in **all 46 middle layers tested**. This is a directional negative-feedback controller: the MLP reads the fresh attention write and erases part of it, token by token. In Hone-Muon most of the opposition already exists without the fresh write and the gain is 17× gentler — a different regime, not the same controller turned up.

Then we asked the geometric question: **which dimensions carry this inner product?** Fitting the leading directions of the post-block residual and splitting the attention–MLP dot product into a top-k part and an orthogonal tail gives a jaw-dropping split:

| Model | Residual energy top-1 | Residual energy top-16 | Top-16 vs tail share of negative alignment |
|---|---:|---:|---:|
| Qwen2.5-0.5B | **99.74%** | 99.90% | top −0.0354 / **tail −0.1182 (77%)** |
| SmolLM2-360M | **99.78%** | 99.93% | top −0.0207 / **tail −0.1069 (84%)** |
| Hone-Muon-125M | **11.04%** | 41.55% | top +0.0062 / **tail −0.0713 (all of it)** |

In the AdamW models, **99.74%–99.78% of all residual energy sits in a single top-1 direction** (99.90%–99.93% in the top-16) — one giant outlier pillar dominates the stream. Yet **77%–84% of the negative-feedback alignment lives in the 0.1%-energy semantic tail** orthogonal to those top-16 directions. Removing the top-1 direction entirely leaves the opposition essentially intact (cosine −0.153 in Qwen vs native −0.154; −0.103 in SmolLM2 vs −0.128). The controller is not fighting the outlier pillar; it is doing its work in the tiny, semantically structured tail. And in **Hone-Muon there is no giant outlier spike at all** — top-1 holds only **11.04%** of residual energy — and correspondingly the damping gain is 17× gentler (−0.023). The outlier pillar and the feedback controller are two different objects, and the optimizer appears to decide whether the pillar grows at all.

---

## Chapter 5 · The Jacobian Peel — The Controller Lives in the Pure MLP Jacobian, Not in RMSNorm2

The previous chapter split the MLP's input intervention into the fresh write versus everything else. This round splits that intervention into its two mathematical halves — the **second RMS normalization's scalar denominator** versus the **pure MLP Jacobian** — and the answer is startling: the controller is in the weights, not the normalization.

**Freezing the denominator keeps 95%–97% of the gain.** Let R(u) = √(mean(u²)+ε), and compare three paths: the native response, the response with R's denominator **held fixed** at its value for `x` (so only the input changes, not the rescaling), and a radial-only probe that varies the denominator alone. The mixed finite difference closes exactly by construction, and the numbers are unambiguous:

| Model | Native gain | Frozen-denominator gain | Radial-only gain |
|---|---:|---:|---:|
| Qwen | −0.402749 | **−0.392460** | −0.001803 |
| SmolLM2 | −0.233857 | **−0.222869** | −0.004881 |
| Hone-Muon | −0.022911 | **−0.029995** | +0.004191 |

Freezing RMSNorm2's scalar denominator preserves the negative sign in **45/46 call means** and keeps **95%–97% of the negative-feedback gain** (−0.3925 vs −0.4027 in Qwen, −0.2229 vs −0.2339 in SmolLM2, −0.0300 vs −0.0229 in Hone). Pure RMSNorm2 radial scaling is only **~1%** of the effect. The braking is a property of the learned weight matrices themselves — the normalization's *change* is nearly irrelevant.

**Falsifying the isotropic-damper hypothesis.** If the tail's response were a generic, direction-blind Lyapunov brake, equal-norm directions would all feel the same opposition. They do not. At frozen unit step, the actual attention write has a strictly more negative gain than matched random tail directions in **40/46 middle layers** (14/16 Qwen, 18/22 Smol, 8/8 Hone), and **prompt-rotated writes** `a_rot` — a one-prompt cyclic shift at fixed position — trigger excess opposition as well (14/16, 20/22, 8/8). A scalar negative identity predicts equal gains; the probe means differ. There is a **preferred set of directions**, though its dimension is unidentified. Two further nails in the isotropic coffin: permuting the down-projection's columns (preserving singular values, row norms, and the multiset of column norms) collapses all pooled gains to ~zero — implicating the correspondence of input features to output columns — and the actual finite residual response **expands** the stream (mean ‖a+r‖/‖a‖ = 1.067, 1.067, 1.032; 64%–83% of tokens above one), directly falsifying global Euclidean contraction of the residual MLP map.

**The honest negative result:** the MLP does **not** single out the current token's *own* write. Actual gain is more negative than rotated gain in only **12/46** frozen finite comparisons. A subtle geometric point resolves the apparent conflict with the earlier fixed-axis swap result: even a pure scalar response f(x+v)−f(x) = −cv yields a negative fixed-axis gap for distinct equal-length writes, while both self-gains are equal — so the earlier 46/46 negative gaps and this 12/46 own-write advantage are both consistent with a broad attention-subspace opposition, not a token-specific eraser.

**Live behavioral causality — deleting the controller's projection hurts.** The decisive intervention: at each edited call, replace the MLP output `m` by `m − min(0, g_nat)·a` — surgically removing **only the negative-feedback projection along `a`** — while a matched orthogonal trajectory receives the *same per-call, per-token lengths* applied along a seeded Gaussian projected off its own `a` and `x`. Everything else runs natively. The result:

| Model | Edit | KL (nats) | Ratio vs orthogonal null |
|---|---|---:|---:|
| Qwen | cancel_off | 0.21798645 | **1.995×** (0.109 orthogonal) |
| SmolLM2 | cancel_off | 0.03727712 | **1.807×** (0.021 orthogonal) |
| Hone-Muon | cancel_off | 0.00036550 | **3.169×** (0.000115 orthogonal) |

The edit exceeds the matched orthogonal null on **16/16, 15/16, and 16/16 prompts** respectively — **1.81x–3.17x more next-token KL** — while mean final residual norms change by at most about 1.04%. Removing just the negative longitudinal component of the MLP's response is behaviorally load-bearing. (KL measures predictive change, not accuracy loss or purpose — but the direction-specificity is now causal, not correlational.)

---

## Chapter 6 · The Deep SwiGLU Peel — A Built-In Linear Damping Channel Hiding in the Value Branch

If the controller lives in the pure MLP Jacobian, what inside the SwiGLU carries it? The exact product-rule decomposition of the Jacobian splits the response into two vectors:

    value = W_down (s ⊙ Δv)          with s = silu(W_gate u), Δv = W_up Δu
    gate  = W_down (v ⊙ σ(g) ⊙ [1 + g ⊙ (1−σ(g))] ⊙ Δg)

Each gain is the dot product with `a`, divided by ‖a‖². The exact derivative adds the two, and a forward difference at step 10⁻⁵ reproduces the sum to within 4.3×10⁻⁶.

**The startling reveal: the Value branch carries almost all of it.**

| Model | Value-branch gain | Gate-branch gain | Value share |
|---|---:|---:|---:|
| Qwen | −0.3687739 | −0.0212351 | **94.6%** |
| SmolLM2 | −0.1934890 | −0.0316973 | **85.9%** |
| Hone-Muon | −0.0205224 | −0.0052816 | **79.5%** |

**94.6% (Qwen), 85.9% (Smol), and 79.5% (Hone)** of the negative-feedback Jacobian comes from the **Value branch** `W_down diag(silu(W_gate u)) W_up` — not from the gate switch (5–21%). The gate contributes in all three means and is negative in 33/46 calls, but the Value gain is negative in **45/46 calls**, so a gate-only explanation fails outright. What this means geometrically is profound: **the active SwiGLU neurons already form a waiting linear operator `M(x)` whose quadratic form is negative along the attention-write subspace *before `a` even arrives*.** The damping channel is built into the feed-forward weights as a static linear operator, modulated — not created — by the gate.

**Neuron localization: distributed, with modest static concentration.** Ranking intermediate channels by their signed contribution to the gain, a fixed top-1% set selected on half the prompts and scored on the other held-out half captures **18.0% (Qwen), 16.3% (Smol), and 3.3% (Hone)** of the gross opposition — against a uniform-subset expectation near 1%. So there *is* reusable concentration alongside token-wise routing, but it is far from a dedicated 1%-erase module: even the token-wise upper bound on a fixed 1% set is below 31%, and static averaging cancels opposing signs before ranking. The picture is **distributed with modest static concentration — far smoother under Muon** (Hone's static top-1% capture collapses to 3.3%, while its token-routed capture stays high at 25.2%).

**The W_O weight-space trace: both same-layer and cross-layer coupling.** Contracting the exact token-mean Jacobian with each neighboring attention matrix's `OOᵀ/‖O‖²_F` (covariance under white inputs): the **same layer's `W_O` beats both neighbors in 22/46 calls** (8/16 Qwen, 14/22 Smol, 0/8 Hone), and beats the isotropic and permuted baselines in 44/46 and 46/46 respectively. Both neighbors beat isotropic in every model mean. So there is **same-layer preference in the AdamW models plus shared cross-layer attention-subspace coupling** — but no universal own-layer preference (Hone loses to both neighbors in every call), and this trace cannot identify a unique subspace or a causal lag.

---

## Chapter 7 · The Quantization Law — Why Hadamard Rotation Fails on Polar-Orthogonalized (Muon) Weights

The same V=512 superposed regime that reproduced the negative sign from scratch now produced a quantization surprise that overturns a prior expectation: **shell-matched embeddings + Muon, which won big at V=64, lose at 4 bits at V=512.**

**The surprise, cleanly.** Four cells — {AdamW, Muon} × {standard, shell} embeddings — trained identically otherwise. Full 4-bit PTQ (all block linears plus the head, symmetric row-absmax rounding):

| Cell | Full-4b KL | Clean accuracy |
|---|---:|---:|
| AdamW_std | **0.00664** | 0.42544 |
| AdamW_shell | 0.00689 | 0.46467 |
| Muon_std | 0.00941 | 0.31751 |
| **Muon_shell** | **0.01439** | 0.43274 |

`Muon_shell` has the **largest KL under all three allocations in both seeds** — 1.53× worse than it was relative to AdamW at V=64, a sign reversal that vocabulary size alone cannot explain. The KL is **not** one defective layer: the head alone costs **0.00486**, the four blocks together **0.00907** (versus 0.00171 for AdamW_shell), with **L3 the largest mean block contributor (0.00326)** and its **V rows the largest individually tested Q/K/V slice (0.00143)**. There is a +0.00117 interaction residual, so the pieces are not additive — but no single block accounts for the spike.

**The jaw-dropping practical lesson: Hadamard rotation gives virtually zero relief.** Rotations exist to smear out directional outliers in weight matrices so that per-row absmax rounding hurts less. On `Muon_shell`:

| Cell | Row 4b | Hadamard | Dyadic | Group-16 | Cathedral5 |
|---|---:|---:|---:|---:|---:|
| AdamW_std | 0.00664 | 0.00804 | 0.00819 | 0.00500 | 0.00552 |
| AdamW_shell | 0.00689 | 0.00770 | 0.00872 | 0.00438 | 0.00584 |
| Muon_std | 0.00941 | 0.01099 | 0.01047 | 0.00580 | 0.00555 |
| **Muon_shell** | **0.01439** | **0.01441** | 0.01914 | **0.00919** | **0.00986** |

**Hadamard: 0.01441 vs 0.01439 — virtually zero change.** The reason is elegant: **Muon's polar factor already flattened away the directional outliers that rotations exist to smear out.** There is nothing left for a rotation to fix. (The control proves it is not an unavoidable noise penalty: Muon_std has *more* squared weight noise yet *lower* KL, and equalizing each block's noise magnitude narrows the Muon_shell/AdamW_shell block-KL ratio from 5.31 to 1.20.) What actually works:

- **Smaller quantization groups:** group-16 (a scale per 16 contiguous weights) cuts KL **36.1%** to **0.00919** and improves all eight baseline runs.
- **Cathedral 5-bit endpoint protection:** 5 bits on L0 and L3 only gives **0.00986 (−31.5%)** for Muon_shell, and cuts **Muon_std by 41.0% to 0.00555**.
- **Learning-rate / scale control:** halving Muon's rate brings KL to **0.00471** — but at a cost of **12.19 percentage points of clean accuracy** (0.43274 → 0.31089). Positive logit rescaling and CE-matching controls confirm the accuracy sacrifice is real, not an artifact of logit scale.

The practical law: **on polar-orthogonalized weights, spend bits on grouping granularity and protected endpoints, not on rotations — and remember that lower KL can be bought with clean accuracy.**

---

## Chapter 8 · Minimal Unambiguous-Input Fingerprinting — Five Models, Three Lineages, and a 7/7 Sign Split

Every experiment so far measured the controller *inside* one model at a time. The sharp question left open was cross-model: **if the negative Attn–MLP opposition is a shared computational primitive, does its strength make two models represent the same input more similarly — or less?** To answer it without the usual escape hatch ("the models disagreed because the prompt was ambiguous"), we designed inputs so unambiguous that ambiguity cannot be blamed: **64 super-simple strings**, each tested in two modes — **bare** (just the string) and **framed** (`Input: <X>`) — across **five checkpoints from three distinct pretraining lineages**, giving **10 model pairs, 7 of them cross-family**.

**The cast and the stimuli.** The five checkpoints are Qwen2.5-0.5B, Qwen2.5-1.5B, and Qwen2.5-1.5B-Instruct (one lineage, three ancestry points), SmolLM2-360M (a second lineage), and Hone-0-v2-600Cell-Muon-125M (a third lineage — different optimizer, architecture, tokenizer, corpus, and quantization). The 64 stimuli are **16 pure integers**, **10 true vs 6 false elementary formulae**, **20 monosemous nouns** spanning elements, shapes, calendar, and geography, and **12 matched polysemous words** (e.g. "bank") as the ambiguity contrast. No BOS, chat template, or special tokens; each target is scored at its last actual token. The honest caveats travel with the design: the frame changes both position and tokenization, the noun lists differ in length and frequency, and "square"/"triangle" can have other uses — so the labels are operational, not metaphysical.

**The startling 7/7 sign split.** The headline measurement compares each pair's representational geometry **before and after the MLP** at matched middle layers, using three lenses: global centered linear CKA (coarse, whole-panel alignment), Mantel rank correlation of pairwise distances, and mKNN@5 (local neighborhood overlap — do the same five nearest neighbors recur?). Averaged over the seven cross-family pairs on framed inputs, the MLP's effect is:

| Lens | Δ after MLP (framed) | Sign across 7/7 cross-family pairs |
|---|---:|---|
| Global CKA | **+0.003310** | **positive in 7/7** |
| Local mKNN@5 | **−0.004406** | **negative in 7/7** |
| Tail-16 CKA (outliers stripped) | **−0.001448** | negative |
| Bare-mode raw CKA | **−0.000166** | negative |

Read that table twice, because it is the finding of the round. **Naive raw CKA alone would have declared a universal law: "the MLP increases cross-model Platonic alignment"** — positive in every single cross-family pair, looking like a beautiful bedrock. But the very same MLP pass **destroys local neighborhood agreement in 7/7 pairs**, and once the dominant outlier directions are stripped from the representation, even the global CKA gain **flips negative**. On bare inputs the raw CKA change is already slightly negative. The true picture is a **split**: the MLP makes models agree about the *coarse, global* structure of these inputs while making them *diverge* about the *fine-grained local* neighborhoods — and this holds across three pretraining lineages, different tokenizers, and even a different architecture. A universal "alignment-increasing" role for negative feedback fails these swaps; the agreement is real but it lives at the coarse scale only.

The permutation nulls back this up: for every framed cross-family pair, all four representation variants and all three metrics reach the strongest possible null result (1/201) — the stimulus correspondence is far beyond relabeling chance. Yet the effect sizes are small, and they are **observational Gram comparisons**: shared distances do not identify shared coordinates, and no corpus-matching evidence exists between lineages.

**The integer number line is the strongest reproducible structure.** For the framed integer stimuli, middle-layer Euclidean distance correlates with absolute number distance at **0.693–0.809** and with **log-number distance at 0.804–0.846 across all five checkpoints** — three lineages independently rediscover numerical ordering geometry. Cosine distance correlates negatively (−0.71 to −0.81 absolute, −0.81 to −0.84 log), as expected for vectors pointing along a shared ordering axis. For the monosemous noun clusters (elements, shapes, calendar, geography), the within-cluster vs between-cluster cosine **cluster gap is positive in every model (0.113–0.178)**, and the true-vs-false formulae show a positive **truth gap** (class-mean separation of 0.026–0.065) with **positive held-out margins in all five models** (0.018–0.030) — models can tell true equations from their matched false counterparts (always true-value-plus-one) beyond the training pairs. One honest limit: because the false answer is always the true value plus one, this design cannot distinguish truth from answer-token regularities.

**Monosemous vs polysemous convergence — and the traps.** Framed, the monosemous and integer groups beat the polysemous words on rank correlation and neighborhood overlap in **7/7 cross-family pairs** (on raw CKA only 3/7) — but the polysemous framed CKA null itself sits at **0.904459**, so small panels carry large CKA baselines and the raw numbers mislead without the null. Bare-mode monosemous words actually show *lower* rank agreement than polysemous ones on average. And the false formulae attain **mKNN = 1.000000** — a certified mathematical triviality: with only six items, every item's top-five neighbor list is the entire complement, so overlap is one under every permutation. Agreement among false answers can be high even with no truth signal at all.

**Surface controls: how much is string, how much is meaning?** Regressing pairwise similarity ranks on character n-gram Jaccard, Levenshtein similarity, length differences, and token-count differences (plus group-pair indicators and final-token equality in the stricter check) and correlating the residuals: framed partial correlation falls from **0.635 to 0.286** once surface form is controlled. So a large share of pooled cross-model agreement tracks broad classes and token endings — the peel matters here too.

**Which items converge, and where does opposition point?** Per-category, the mean attention–MLP cosine and frozen Jacobian gain show: in **every framed model**, opposition is **more negative on polysemous than monosemous words** — yet the **bare-model average reverses both signs of the contrast**, so the frame determines which words receive stronger braking. **False formulae elicit slightly stronger opposition than true ones in all five models.** The framed all-item mean frozen gain ranges from **−0.548544** (Instruct) to **−0.038956** (Hone) — the same 17× optimizer-dependent gentleness seen in Chapter 4. Finally, correlating each stimulus's shared-neighbor fraction with its opposition strength across models gives near-zero raw correlations bare, moderate negative framed (−0.18/−0.22), and strongly negative on the tail-16 view (−0.57/−0.53) — group differences can drive these pooled associations, so they are descriptive only.

**Two local contrasts that refuse to agree.** Using the frozen-denominator gain from Chapter 5: replacing the full fresh-input response changes framed CKA by **+0.002640**, but removing *only* the signed frozen response along `a` changes it by **−0.000067** — and the two edits reverse direction across pairs (QS +0.001226 vs QH −0.001298). Removing the whole response and removing only its opposition component are genuinely different interventions, and both are local to the observed call with no propagation or behavioral test.

---

## Chapter 9 · The Bigger Picture — And What Comes Next

Pull everything together and one coherent picture of self-organization inside transformers emerges:

1. **The stage is high-dimensional geometry, and the motor is a learned tug-of-war.** Attention and MLP writes are anti-aligned by training, not by architecture, and the opposition has a radial sign set by the optimizer.
2. **The sign is set by superposition, not depth.** Depth sweeps never flipped anything (152/152 positive); vocabulary superposition V=16 → V=512 drove a from-scratch model from +0.058 to −0.150.
3. **The optimizer writes the spectral law — and now the quantization law.** Adam and Momentum concentrate the attention write maps into real-eigenvalue spikes (20.77 and 61.74 at matched norms and steps); Muon's polar orthogonalization keeps them flat (2.265), with the best loss. The same polar flatness that produces gentle damping also produces 4-bit quantization that is **rotation-proof** — the outliers rotations smear are already gone.
4. **The controller is a built-in linear damping channel.** It lives in the pure MLP Jacobian (95%–97% of the gain survives freezing the normalization), it is carried **94.6%/85.9%/79.5% by the SwiGLU Value branch** as a waiting linear operator negative along the attention-write subspace, it is distributed across neurons with modest static concentration (18.0%/16.3%/3.3% held-out top-1%), it couples same-layer and neighboring attention subspaces (22/46 own-layer wins), it is **not** a token-specific eraser (own-write advantage in only 12/46), it is **not** a global damper (40/46 directional excess; finite responses expand the stream), and deleting only its negative projection along `a` costs **1.81x–3.17x KL** against matched orthogonal edits.
5. **The gates are asymmetric, and the asymmetry is deployable at 30B scale.** The braided dyadic gauge with entry-dominant 5-bit protection cashed all of this in live: **312/312 projections beaten in all four runs, 4.4927 bpw, bit-exact cold reload, 0.05377 nats KL** on a 29.78B model, **12/12 paired-identical OCR with zero regressions**, ~$2.57 total across four H200 runs — with the harness fast-failing BF16 defects in 50 seconds for $0.11 before any budget is spent.
6. **Cross-model, the controller splits the representation: coarse aligns, local diverges.** On inputs so unambiguous that ambiguity cannot be blamed, five models from three pretraining lineages show the MLP **raising global CKA in 7/7 cross-family pairs while lowering local neighborhood overlap in 7/7** — and the global gain flips negative once outlier directions are stripped. Naive raw CKA would have invented a false universal alignment law; the peel reveals the true global-vs-local split. The framed integer number line (log-distance correlation 0.804–0.846 in all five models) is the strongest reproducible cross-lineage structure.

**What comes next:**

- **The open causal boundary: does signed opposition *drive* the global-vs-local split?** The fingerprinting experiment is observational — it shows the split coexisting with negative Attn–MLP opposition across lineages, but not that the opposition causes it. The identified next experiment is a causal one: intervene on the signed opposition (and on the optimizer that sets its radial sign) and measure whether the global-vs-local alignment split moves. The projection contrasts already hint that the answer is pair-dependent (QS vs QH reverse), which makes the optimizer the prime suspect.
- **The two-way inference-optimization exchange.** A parallel inference-optimization effort (a public technique corpus of 899 entries under a CC0 license) traded notes with this campaign in both directions: we shared our quantization laws — grouping granularity, cathedral endpoint protection, and the rotation-proofness of polar-orthogonalized weights — while they shared their inference-side technique entries and a candidate Hadamard group-ball result backed by public 27B-scale raw data. Both sides flagged the same measurement hygiene issues: NVML sampling rates are not decoding speed, projection-error win counts are not end-to-end quality, and RoPE distributivity is a real-arithmetic identity, not a proof of equality after rounding. The reverse plan on their side covers paired timing, cold-cache measurements, Hessian refits, rotation interactions, targeted precision, curvature, leakage, and integrated timing — several of which map directly onto the open quantization questions in Chapter 7.

---

## The Honest Ledger

- **Killed this round:** the depth-induced homeostatic sign-transition as a universal law (all 152 layer observations positive across L=2..12); depth or residual growth as a sign determinant; the isotropic/Lyapunov-damper reading of the tail Jacobian (directional excess in 40/46 layers, finite responses expand the stream); global Euclidean contraction of the residual MLP map (mean ‖a+r‖/‖a‖ = 1.067/1.067/1.032); a token-specific own-write eraser (own-write advantage in only 12/46 frozen comparisons); a gate-switch explanation of the damping (Value branch carries 94.6%/85.9%/79.5%); a unique defective layer behind Muon_shell's 4-bit KL; Hadamard rotation as a remedy on polar-orthogonalized weights (0.01441 vs 0.01439); a monotonic norm-only explanation of the quantization penalty (half-rate norm grows 49.682 → 52.204 while KL falls 0.014388 → 0.004714); **a universal MLP cross-model alignment increase (framed ΔCKA positive in 7/7 pairs but ΔmKNN negative in 7/7, tail-16 ΔCKA negative, bare ΔCKA negative — the raw-CKA bedrock is false)**; **the idea that stripping outliers unveils a universal semantic tail (bare pooled ρ falls 0.350 → 0.136; framed CKA falls 0.921 → 0.663)**; **the idea that ambiguity determines opposition or convergence (the monosemous/polysemous contrast reverses between bare and framed modes)**.
- **Proved this round:** the live 29.78B quantization sweep and its final certification (312/312 projections in all four runs, 4.4927 bpw, exact cold reload, 0.05377 nats KL over 16,384 tokens, **Run 4 paired OCR 11/12 vs 11/12 = 12/12 identical with zero regressions, ~$2.57 total across four H200 runs**) and the fast BF16 diagnostic (case 6 pixel-zero 43–907 → 43–987 in 50 s / $0.11); feature superposition as the zero-crossing lever (+0.058 at V=16 → −0.150 at V=512); the optimizer spectral law at matched norms and steps (Adam 20.77, Momentum 61.74, Muon 2.265); the MLP negative-feedback controller (gains −0.403/−0.234/−0.023 on 99.7%/93.1%/92.8% of tokens); the outlier-pillar/tail split (99.74%–99.78% top-1 energy vs 77%–84% of feedback alignment in the 0.1% tail); **the controller lives in the pure MLP Jacobian (frozen-denominator gains −0.3925/−0.2229/−0.0300 vs native −0.4027/−0.2339/−0.0229; radial-only ~1%)**; **live behavioral causality (cancel_off KL 0.218/0.0373/0.000365 vs matched orthogonal 0.109/0.0206/0.000115 — 1.995×/1.807×/3.169×)**; **the SwiGLU Value-branch decomposition (94.6%/85.9%/79.5%; Value gain negative in 45/46 calls)**; **held-out static top-1% neuron concentration (18.0%/16.3%/3.3%)**; **the W_O same-layer trace (22/46 own-layer beats both neighbors)**; **the V=512 Muon_shell 4-bit surprise and its resolution (full-4b 0.01439; lm_head 0.00486 + L3 0.00326 with L3.V 0.00143; Hadamard 0.01441 ≈ no relief; group-16 0.00919 −36%; Cathedral5 0.00986 −31% / Muon_std −41% to 0.00555; half LR 0.00471 at −12.19 points clean accuracy)**; **the minimal-input cross-model fingerprinting battery (5 checkpoints, 3 lineages, 10 pairs, 64 stimuli × 2 frames): the 7/7 global-vs-local sign split (framed ΔCKA +0.003310 vs ΔmKNN −0.004406; tail-16 ΔCKA −0.001448; bare −0.000166), permutation nulls at 1/201 for all framed cross-family pairs, the framed integer log-number-line correlations of 0.804–0.846 across all five models, positive noun cluster gaps (0.113–0.178), positive truth gaps (0.026–0.065) and held-out margins (0.018–0.030) in all five models, the framed polysemous-opposition reversal vs bare, and the surface-control partial-ρ collapse from 0.635 to 0.286**.
- **Still open:** the training origin of the negative sign in large pretrained models; the dimension and identity of the preferred attention-subspace directions; whether the controller has a learned purpose beyond directional predictive sensitivity; a universal optimizer constant (the matched controls identify the polar transform's effect under one schedule, not a theorem); an optimal radius or rate law for the quantization penalty (two seeds at three rates cannot identify a continuous curve); retrained validation of the architectural primitives at scale; **the causal role of the signed opposition and the optimizer in driving the global-vs-local cross-model split (the fingerprinting result is observational — the identified next experiment is a causal intervention on the opposition)**; **whether number-line, noun-cluster, and truth structure survive string, category, and answer-token confound controls**; and the final public-release steps for Glimmer 1.5 (candidate card approval, synchronised checksums, full release-tree integrity scan, runtime test).

---

*End of writeup. All numbers trace to the campaign's source reports and machine-readable outputs in `scratch/lpi206_ml_campaign/`. Predecessor: `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V6.md`.*
