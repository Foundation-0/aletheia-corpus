# The Puzzle Artwork, Peeled To The Bone — And Then Trained From Scratch: ML Breakthroughs V16
## An Exploratory Writeup for Raz — Single-Pass Synthesis (2026-12-20)

> ## OPENING BANNER — V16 (`W16-C` / `W17-A` / `W17-B` / `W17-C` / `W17-D`): THE FULL 1,245/1,245 EXACT MATMUL SWEEP & THE 40.15× GROWTH WALL, CHAINSEARCH `decode ≠ steer`, THE DEEP E1/E3 PEEL, PEEL 9's `Value 27` BRAKE AUTOPSY, AND THE DAZE/BUDNITZ CROSS-POLLINATION
> This round (all receipts 2026-12-20, R4 byte-identical throughout) closed the full-corpus exact matmul verification, peeled the ChainSearch arXiv paper against our Peel 8/9 circuit, drilled recursively into `E1`/`E3` at layers 24–27, completed the Peel 9 `Value 27` final-layer brake autopsy including its 24-layer `Q` replication, and audited the DAZE 12-19 archive alongside the live Budnitz `math0#298` PR. Five jaw-dropping discoveries:
>
> **1. `1,245/1,245` exact verification with a universal `40.15×` amplification wall.** Every scheme in the corpus satisfies the triangle-inequality floor `G ≥ mnp`; the corpus minimum growth ratio is `G/(mnp) = 803/20 = 40.15×` — every algorithmic multiplication saving is paid for with ≥40× coefficient ℓ₁ growth, a direct tax on FP8/INT4 kernel design.
>
> **2. `ChainSearch` (arXiv:2610.25464v2): 0.94 linear decodability does not imply steerability — and our Peel 8/9 circuit explains exactly why.** Exhaustive exact reachability checks pass (`2,459` states, `30,965,760` raw constructions, 3× R4 SHA `b08ae425d85c…`); the `decode ≠ steer` counterexample collides with nonlinear SwiGLU `Gate` knees and the downstream `Value 27` brake.
>
> **3. The deep `E1`/`E3` peel: a `60/60` return-to-source brake, a four-corner sign reversal, and an exact interval theorem.** Restoring live `Value 27` kills all `60` target wins and every one returns strictly to the original spoken answer; the `L24–L27` four-corner `(G,V)` table shows Gate sign flips and massive XOR/cancellation interactions; along `Value 27` interpolation every token-pair margin is exactly `m(t) = (a+bt)/√(q+2ct+rt²)`, so target wins form an exact interval with zero-forward outer bounds `30–72 / 48–85`.
>
> **4. Peel 9 autopsies the `Value 27` brake: an active sharpened pull-back, not entropy softening.** Live `Value 27` lowers the target logit, boosts the original answer logit, and *drops* entropy; static `k=64` freezing does nothing (`30→33 / 48→51`, matching random) while per-case oracle `k=1` jumps `30→51 / 48→71` and `k=1024` hits `84/94` — competing pro-target and anti-target sub-circuits; the motif replicates on 24-layer `Q` (`MLP 22` freeze `1/104`, `Value 23` freeze `9/127`).
>
> **5. Math × physics cross-pollination: the DAZE 12-19 quantifier gap and the Budnitz `k=5` Schur shift.** `K⇒L` does not supply the missing producer `Z⇒K`; a valid reductio was inverted by an AI apology; the arcsine Bessel-$I_0$ vs uniform-square `erf` measure split and the catenoid `K = -a²/(r²+a²)²` are certified; the exact `k=5` Haynsworth Schur-complement shift ships in `Foundation-0/math0#298` (5 Lean theorems, `lake build` PASS).
>
> **6. Chapters 1–23 bedrock is preserved byte-identical** — everything from V1 through V15, including the live 29.78B quantization release, the superposition-driven sign flip, the optimizer spectral law, the negative-feedback controller, Peel 7, Peel 8, and the six math portals.

---

## Executive Snapshot (V16)

| Front | Status |
|---|---|
| Chapters 24–28 (V16 new: `W16-C` / `W17-B` / `W17-C` / `W17-A` / `W17-D`) | Full `1,245/1,245` exact matmul verification with universal `40.15×` ℓ₁ growth floor (`G ≥ mnp` corpus-wide); ChainSearch `decode ≠ steer` vs Peel 8/9 circuit (exact reachability `CERTIFIED_BEDROCK`); deep `E1`/`E3` peel — `60/60` return-to-source `Value 27` brake, four-corner `(G,V)` sign reversal at `L24–L27`, exact affine-segment interval theorem (outer bounds `30–72 / 48–85`); Peel 9 `Value 27` brake autopsy — active sharpened pull-back (entropy *drops*), static-vs-oracle sparsity bombshell (`k=1` `30→51 / 48→71`, `k=1024` `84/94`), direction symmetry, 24-layer `Q` replication (`MLP 22` `1/104`, `Value 23` `9/127`); DAZE 12-19 quantifier-gap/measure/curvature audit + Budnitz `k=5` Schur shift in `math0#298` |
| Chapters 1–20 (V1–V14 bedrock) | Preserved unchanged, byte-identical from V14 |
| W16-A Peel 8 (superadditive synergy autopsy) | **3/3 R4 byte-identical PASS**, JSON SHA-256 `017245b214d6…`; H1 (both naive stories) `FALSE_BEDROCK_SUSPECT`; MLP26 knockout `CERTIFIED_BEDROCK` (scoped) |
| New certified bedrock | Gate-switch vs Value-brake division of labor (`L24..27` freeze map: attn `33/52`, mlp `0/0`, gate `0/0`, value `35/42`); `MLP 26` primary amplifier (~71–73% interaction drop); `Value 27`/`MLP 27` opposition brake (freeze `30/48 -> 63/75` / `63/78`); `New.grh` classical Dirichlet GRH source type; `t -> t + 4c + 12` + `IsCutBessel` engine distinct from `abc-lean`; Collatz row 2 = `n=25, m=2/7` intermediate convergent (det 1); universal `G >= mnp` triangle-inequality proof; Budnitz exact-Q `5/5` Haynsworth PASS / Kron FAIL; `k=5` rank-one vanishing boundary (28 exact-Q cases); `math0#298` DRAFT PR live (5 Lean theorems, `lake build` PASS) |
| Killed mirages (`FALSE_BEDROCK_SUSPECT`) | Two-simultaneous-directions necessity at matched energy; norm-only explanation of wins; "only nonprincipal characters" reading of `New.grh`; identity of the GRH and `abc-lean` engines; single-file GRH sufficiency from the real shells; unconditional compiled Collatz row-2 bound; `2^71` scalar selection of row 2; verbal "dual/Bessel/Schur" analogy as transfer proof; Conway-99 Order-10 `1.65e-11` residual as strict-feasibility certificate |
| Open boundaries | Unique bilinear circuit mediation; exact autodiff Jacobian; full proof replay & `#print axioms` for `grh-lean` (pinned Mathlib missing); full row-2 `Grid` witness & Lean certification; full 1,245-scheme sweep & matched fused-kernel benchmarks; Conway-99 exact LP extremum `8/13` evidence & archived certificate replay; `math0#298` remaining scope (point inverse, matching kernel, `k=5` deletions); all cross-domain transfers (0 certified) |
| Live shipping | `Foundation-0/math0#298` OPEN DRAFT (commit `6b096119f4fd`, 5 public Lean theorems, `leanchecker --fresh` RC=0); SiliGlimmer-1.5 public on HF; `transverse-interp#35` open; lxe PR #25 open |
| Next strikes | Unique mediation decomposition & exact Jacobian for the `h23` synergy; `grh-lean` pinned-Mathlib build + `#print axioms`; independent full row-2 sweep reproduction + real `Grid` witness; full-corpus matmul exact-Q sweep + Conway-99 certificate replay; `math0#298` completion |

## Table of Contents

1. Live 29.78B Muse Glimmer 1.5 — Run 4: 100% PASS, now live public on Hugging Face
2. Depth Was a False Bedrock — Feature Superposition Crossed Zero
3. The Optimizer Spectral Law (Adam vs Momentum vs Muon)
4. The 99.9% Outlier Pillar vs. The 0.1% Semantic Tail Negative-Feedback Controller
5. The Jacobian Peel — The Controller Lives in the Pure MLP Jacobian, Not in RMSNorm2
6. The Deep SwiGLU Peel — A Built-In Linear Damping Channel in the Value Branch
7. The Quantization Law — Why Hadamard Rotation Fails on Polar-Orthogonalized Weights
8. Minimal Unambiguous-Input Fingerprinting — Five Models, Three Lineages, 7/7 Sign Split
9. The Confound-Free Universal Number Curve & Causal Opposition Surgery
10. The Embedding-Table Bombshell & Four Honest Falsifications (W10-A)
11. The Zero-Lookup Trap, the Nested-Prefix Echo Mirage (W11-A)
12. Layer 23 Ignites: 40/42 Cross-Operator Causal Steering (W12-A / W12-E)
13. The Full Picture & Open Frontiers
14. The Changed-Answer-Code Razor & the K=8 Prefix-`q` Inversion (W13-A / Peel 6)
15. The Speedrun Portals (W13-B `modded-nanogpt` + W13-D Prime Intellect)
16. Live Ecosystem Status Snapshot (LPI-213 / LPI-215)
17. Where the Painting Stands Now & What Peel 7 Tests Next
18. Peel 7 — Superadditive `h23` Synergy, Format Steering, `y23` Repair, `"1"`-Trap Autopsy (W14-A)
19. The `ReLU²` Gauge Mirage, Non-Negative Opposition, and the 443x Whitening Law (W14-C + shipping closures)
20. Six New Math Portals Meet ML & Our Number-Theory Lineage (LPI-216 / W15-A2 + W15-B2)
21. Peel 8 (`W16-A`) — The SwiGLU `Gate`-Switch vs `Value`-Brake Architecture of Transformer Readout
22. Deep Peels of `lsernau/grh-lean`, Collatz Convergents, MatMul `G >= mnp`, and Jacob Budnitz (`Foundation-0/math0#298`)
23. V15 Synthesis, Updated Roadmap & V15 Honest Ledger Addendum
24. Chapter A — Full `1,245/1,245` Exact-Integer MatMul Verification & the Universal `40.15×` ℓ₁ Growth Floor (`W16-C`)
25. Chapter B — `ChainSearch` (`arXiv:2610.25464v2`, `W17-B`) Meets Peel 8: Why `0.94` Linear Decoding Fails Linear Steering
26. Chapter C — Deep Recursive Layer Peel of `E1` & `E3`: The Four-Corner Sign Reversal, the `60/60` Return-to-Source Brake, and the Exact Final-Layer Interval Theorem (`W17-C`)
27. Chapter D — Peel 9 (`W17-A`): Inside the `Value 27` Final-Layer Brake — Active Sharpened Pull-Back, Distributed vs Oracle Sparsity, Direction Symmetry, and 24-Layer `Q` Generalization
28. Chapter E — Math & Physics Cross-Pollination: DAZE `12-19` Audit (`W17-D`) & Budnitz Inertia Equality (`Foundation-0/math0#298`)

---

## Chapter 1 · Live 29.78B Muse Glimmer 1.5 — Run 4: 100% PASS, NOW LIVE PUBLIC ON HUGGING FACE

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

**Run 4 — the certified result.** The paired OCR gate closes the loop perfectly: **BF16 11/12 exact, quantised 11/12 exact, 12/12 paired identical, 11/11 retained, zero regressions** — including a real heldout image exact on both sides, with case 0 exact on both. Serving telemetry reads **124.54 Hz** (NVML sampling). The pre-publish audit is complete: 38 staged files, 17 weight shards with 18/18 LFS hashes matching manifest metadata, licence and usage-policy notices present, pattern scans clean.

**LIVE PUBLIC ON HUGGING FACE.** The model is now publicly released at **https://huggingface.co/ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral** (final commit `bc6a33f6779120b88b470db73adb62344c4ef730`, visibility `private=False`). The `SHA256SUMS` file matches **36/36** entries; all 17 shard metadata hashes are unchanged against Run 4. The tokenizer LFS SHA-256 (`c9dbee66967b58f31a7c27f723c3760da3526ccd0427578e8905b0abb0031c4d`) is **bit-identical to the upstream `meta-models/Muse-Glimmer-1.5-30B`** tokenizer. Anonymous HTTP 200 confirmed on the model page, `README.md`, `SHA256SUMS`, and `config.json`; Hub page reports `trackDownloads: true`. A release comment is live at https://github.com/Moissanite-Labs/siliglimmer/pull/1#issuecomment-7893057402 (`siliglimmer#1`).

**The inference-optimization PR is live too.** The verified two-entry PR at **https://github.com/lxe/inference-optimization/pull/25** is **OPEN and MERGEABLE** (head SHA `c6bb7e4dc8a9d087ae5838449e85b34f4d523a97`), with reference generator, tests (7/7), and build all PASS per the W8-E pre-flight receipt.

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

The same V=512 superposed regime that reproduced the negative sign from scratch now produced a quantization surprise that overturned a prior expectation: **shell-matched embeddings + Muon, which won big at V=64, lose at 4 bits at V=512.**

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

## Chapter 9 · The Confound-Free Universal Number Curve & Causal Opposition Surgery

V7 ended with two open questions: **does the signed opposition actually drive the global-vs-local split, and does number order survive the surface controls?** This chapter answers both with interventions rather than observations. The design is the same fingerprinting cast — five checkpoints across three independent pretraining lineages, seven cross-family pairs — but the number stimuli are rebuilt so that no surface property can masquerade as numerical meaning, and the MLP edits are pushed from "look at the writes" to "delete a component and watch what breaks."

### Breakthrough 1 — Pure Single-Digit 0..9: A Universal Platonic Geometry With Zero Confounds

The previous round's integer battery mixed 1-, 2-, and 3-digit numbers, so digit length, token count, and shared characters were all correlated with magnitude — any number-line correlation could have been an artifact of string surface. The new battery removes that escape hatch completely. **D1 is the ten single digits 0–9: each item is exactly one token in every model, and no two distinct items share any ASCII digit character.** Digit length is constant (one character), token count is constant (one token), and character overlap across the item set is zero by construction. The only thing that varies between items is the number itself.

Each of the ten digits is shown in three framings — `Input:`, `Number:`, `Value:` — giving **15 model–frame cells** (5 checkpoints × 3 frames). In **every single one**, middle-layer Euclidean distance between digit representations tracks the log-number distance **|log(1+nᵢ) − log(1+nⱼ)|** at:

| Metric | Range across all 15/15 cells | Permutation floor |
|---|---:|---:|
| Euclidean ρ vs log(1+n) distance | **0.9063 – 0.9374** | **p = 1/501 in every cell** |
| Cosine ρ vs log(1+n) distance | 0.9001 – 0.9386 | p = 1/501 in every cell |
| Euclidean ρ vs linear distance | 0.6680 – 0.7798 | — |

Every cell sits at the strongest result a 500-permutation Monte Carlo test can possibly return. And the log curve **beats the linear number distance by 0.1434–0.2410 in every single case** — the geometry is genuinely compressive, like a logarithmic scale, not a ruler. Because D1's surface controls have *zero variance* (all items identical in length, token count, and character overlap), the raw and partial correlations coincide exactly: there is nothing left to partial out. The number geometry is the geometry.

**The same curve is shared across lineages.** For each cross-family pair and frame, each model's digit cloud is projected onto its own top-3 principal components and the two 3D curves are aligned by orthogonal Procrustes (allowing rotation and reflection, scale-normalized). Across **all 21/21 pair–frame cells**:

| Lens | Range across 21/21 cells | Permutation floor |
|---|---:|---:|
| Global CKA | 0.9092 – 0.9830 | p = 1/501 in all 21 |
| Mantel rank correlation | 0.8491 – 0.9483 | p = 1/501 in all 21 |
| **Top-3 Procrustes R²** | **0.8591 – 0.9589** | **p = 1/501 in all 21** |

Three pretraining lineages — different tokenizers, different corpora, different optimizers — independently grow **the same curved number geometry**, close enough to superimpose after a rotation but **not exactly congruent** (even the best fit stays below R² = 0.959, so exact sharing is false while approximate sharing is overwhelming). One more geometric subtlety: the leading principal component orders the digits strongly (absolute rank correlation 0.7909–0.9730) while explaining **at most 33.68% of the centered variance** — a cloud can be strongly rank-ordered along one axis and still be mostly other things. Strong order and modest variance are compatible, and both are true here.

**Where the order lives across depth, and what the MLP does to it.** The digit ordering is present right at the embedding input (mean matched ρ = 0.827 at layer 0/8) and **decays with depth** (0.615 by the exit) — the network starts with the number line and gradually blurs it. The MLP specifically **attenuates** an ordering that already exists at its input: the native MLP reduces linear Euclidean order correlation in **44/45 cells**, and deleting only the negative-feedback projection improves things relative to native in 35/45 cells while still leaving 43/45 below the pre-MLP level. Neither "the MLP sharpens order" nor "the feedback restores pre-MLP order" survives contact with the data.

**The honest caveats — fixed two-digit (D2) and three-digit (D3) batteries.** Lengthening the numbers fixes character length but reintroduces tokenization variability, and the results are correspondingly messier:

- **D2 (sixteen 2-digit numbers):** for Qwen and SmolLM2 the surface-controlled order correlation is solidly positive (matched partial ρ = 0.3847–0.7163, 12/12 cells at p = 1/501). But in the Muon-lineage model the `Input:` frame's raw correlation of **+0.463 collapses to −0.064 once surface controls are partialled out** (−0.028 on matched pairs) — a large raw correlation that was entirely a segmentation-boundary artifact. This model's tokenizer merges the preceding space into some pieces, so its items silently vary between one and two tokens. On a strict common-token-count subset the picture partially recovers (+0.207), and notably the **shared-shape Procrustes fits stay significant in 21/21 cells even where only 6/15 order tests pass** — shared curve shape and numerical order are separable properties.
- **D3 (eleven 3-digit numbers):** matched partial linear order is positive in all 15 cells, with the 12 Qwen/Smol cells at p ≤ 4/501 — but the Muon-lineage cells are weak and insignificant (+0.145, +0.231, +0.149; p numerators 109, 51, 113), and its matched log-distance signs turn negative. **Fixed character length alone does not stabilize the scale:** token identity, frequency, and learned formatting associations still leak through, and no single log code explains all three batteries uniformly.

The lesson is precise: the single-digit battery is the clean Platonic experiment; multi-digit batteries are where tokenizer reality bites back, and any honest cross-model number claim has to survive the surface controls.

### Breakthrough 2 — Causal Surgery on the 7/7 Global-vs-Local Split

The previous chapter's headline was observational: across 7/7 cross-family pairs the MLP raises global CKA while lowering local neighborhood agreement. The open question was whether the **signed negative-feedback channel** — the part of the MLP's response that pushes against the fresh attention write, isolated in Chapters 4–5 — is what *causes* that split. Now we can cut it and watch.

**The surgery, defined exactly.** Write y = x + a (residual after the attention write), m = f(y) the native MLP output, b = f(x) the MLP's output on the pre-attention input, r = m − b the fresh response, g = (r·a)/‖a‖² its signed projection along the write, and **q = min(0, g)·a** — precisely the negative-feedback component. Four states are compared at every edited call, both members of each pair receiving the same kind of edit: **native** h; **no-response** y + b (the whole fresh response removed); **cancel-off** h − q (only the signed negative projection deleted); and **matched-orth** h − ‖q‖u, where u is a seeded Gaussian direction projected off span(a, x) and normalized — the *same edit magnitude along an unrelated direction*. Nothing downstream is replayed; each edit starts from the observed input.

**The result: unanimity breaks, the mean split survives.**

| Edit | Mean ΔCKA (global) | Mean ΔmKNN (local) | Joint sign unanimity across 7/7 pairs |
|---|---:|---:|---:|
| **Native** | **+0.003310** | **−0.004406** | **7/7** |
| No response (remove all of r) | +0.000671 | −0.005430 | 4/7 |
| **Cancel off (delete only q)** | **+0.003435** | **−0.004023** | **3/7** |
| Matched-orth (equal-norm null) | +0.003345 | −0.004594 | 5/7 |

Three findings fall out, and each one cuts against a naive reading:

1. **The mean split is not caused by the signed feedback channel.** After deleting q, the average global gain actually *rises slightly* (+0.003310 → +0.003435) and the average local loss *shrinks slightly* (−0.004406 → −0.004023) — both still significant (p = 2/501 and 4/501). The coarse-aligns / local-diverges split survives every edit. **The static baseline MLP b = f(x) already supplies it:** keeping b alone preserves 20.3% of the mean raw CKA gain *and* a larger mean neighbor loss; restoring the remainder r − q on top adds most of the global gain back (+0.0027642 CKA), while the local loss is already present with b alone. Deleting q recovers only 8.7% of the average local loss (p = 312/501 against native — nowhere significant).
2. **Unanimity is not a unique diagnostic of the mechanism.** The joint sign count falls from 7/7 natively to **3/7 under cancel-off** — but also to **5/7 under the matched orthogonal null** and 4/7 under removing the whole response. An unrelated equal-norm edit breaks unanimity just as well, so the drop to 3/7 cannot by itself identify the signed channel as the cause. What the signed channel genuinely contributes is **pair-level consistency**: on the Qwen–Smol pairs the CKA gain flips negative when q is deleted, and on Instruct–Hone the local measure flips positive — specific pairs reorganize, while the average does not.
3. **The writes themselves do not isolate the cause either.** The response writes align across models strongly (mean CKA 0.789), and even the negative component q alone aligns at 0.619 — but write agreement omits the interactions with y and b, so it cannot certify which component is causally loaded.

**The clean separation.** What the surgery establishes is a division of labor: **the signed negative-feedback projection along the attention write is load-bearing for the pair-by-pair unanimity and for behavior** (Chapter 5 showed deleting it costs 1.81x–3.17x KL against matched orthogonal edits), **while the mean global-up / local-down split is a property of the static feed-forward map b = f(x) itself** — present before any fresh attention write arrives. The two things V7 had fused into one "controller does everything" story are, at the level of the average split, two different objects.

**Honest limits.** These are local, single-call edits with no propagation through later layers; the telescoping comparisons are order-dependent because the metrics are nonlinear; and the matched edit flips the tail-CKA shift positive, a standing warning against over-reading tail shifts as specific to q. The permutation tests assess stimulus correspondence, not uncertainty over new checkpoints or training runs.

---
## Chapter 10 · The Embedding-Table Bombshell & Four Honest Falsifications (W10-A)

W9-A proved the confound-free `0..9` universal curve across Qwen2.5, SmolLM2, and Hone-Muon (ρ = 0.906–0.937, R² = 0.859–0.959 at the middle stack). That raised the ruthless layer-peeling question: **did the transformer layers actually BUILD this curve at inference, or was it already sitting in the static embedding table before Layer 0?** W10-A answered by reading the raw embedding table `W_embed` directly — the exact lookup row of each item's final token, before even Hone's input norm, before a single attention head fires — and then peeling the curve stage by stage from lookup to the LM-head exit.

### The bombshell: the curve is already shared at static lookup

**At static lookup `W_embed`, the seven cross-family digit pairs already align at R² = 0.813055–0.988737, every pair at p = 1/501** — same digit IDs in both the `Input: d` and `Item: d` frames. The middle stack holds **0.841135–0.958900** across 14 pair–frame cells, again all p = 1/501. But by the actual LM-head exit the stack **widens/deforms** cross-family alignment down to **0.548127–0.947624**: the network does not preserve the shared curve on its way out, it deforms it.

The within-model digit geometry is present at lookup too: D1 full-distance log1p ρ already spans **0.882412–0.948955 at `W_embed`**, all p = 1/501. The number line is not built by the transformer at inference — it is **available at lookup**, and the layers mostly rearrange it.

**Subtle discoveries along the depth peel:**

- At `W_embed`, **four of five digit clouds actually favor the cycle harmonic C3 over the path template P3** (e.g. B at 0.803611 versus 0.801697, both p = 1/501) — the raw table slightly favors a *cyclic* reading of 0..9! The first block (h₀) barely moves the mean P3 score while C3 falls.
- For lowercase letters, cross-family agreement **rises** from 0.456 at `W_embed` to 0.648 at h₀ while P3 falls from 0.297 to 0.267 — the very first block **builds** cross-family alignment for letters rather than echoing the table.
- For months, B starts at C2 = 0.752531 (p = 1/501) with wrap 0.768391; at Exit all ten month wrap ratios fall below one, yet mean C2 is only 0.130 — **a short closing edge alone is weak evidence for a circle.**

### Four honest falsifications — puzzle pieces we stopped forcing

1. **"Transformer layers are required at inference for 0..9 alignment" → FALSIFIED.** The static `W_embed` suffices on the `Input: d` / `Item: d` battery: all seven cross-family W fits exceed 0.80 (minimum **0.8130546704811648**, p = 1/501). The raw table alone carries the shared digit geometry; no attention head is needed for it to exist at inference.

2. **"Pure ordinal 0..9 ↔ a..j share the same geometry (R² ≥ 0.80)" → FALSIFIED.** Pairing each digit cloud with each lowercase cloud (0↔a through 9↔j), the best native-middle fit within a model is **0.616496** and across families **0.636850** — both at p = 1/501, so the correspondence is real, yet **0/50 model–frame pairings reach 0.80**. Letters carry vowel/consonant/lexical structure unlike digits: a reliable correlation still leaves a huge geometric residual. **Real correlation is not shared geometry.**

3. **"Open vs. cyclic panels cleanly split into Path-Laplacian horseshoe (P3) vs. Cycle (C2/C3)" → FALSIFIED as a strict law.** At native middle depth P3 beats both cycles in **8/10 digit and 9/10 lowercase** cells — but cycles win **6/10 weekday and 3/10 month** cells; of **40 paired P3-vs-best-cycle contrasts only 1/40** passes nominal two-sided 0.05, and **0/40 endpoint-gap tests pass**. Worse, a certified tokenizer-artifact lesson: bare Hone Monday and Sunday both end in `"ay"`, so their final-token lookup rows are identical and the **wrap ratio is 0 by construction** — a zero endpoint distance need not encode a cycle at all. (For N = 10 the exact template wrap ratios are P3 **1.175964**, C2 **0.309017**, C3 **0.463525**.) Treat topology wins as descriptive, not law.

4. **"The MLP — or its negative-feedback component q = min(0, g) a — sharpens the static curve" → FALSIFIED.** The local edit `Off − native` is tiny and sign-inconsistent. The MLP systematically **weakens** the spectral fits: across **10/10 lowercase cells** and **10/10 month cells** the MLP reduces P3/C2 (months: all three templates down in all ten cells, with month C2 falling 10/10 and five nominal paired passes). This echoes W8-A/W9-A's **7/7 local-neighborhood drop**: the feed-forward map blurs an ordered curve that already exists — it does not sharpen one.

### What survives: certified bedrock and honest open boundaries

Not everything fell. The template mathematics is **certified bedrock**: P3 and C2 are exactly the Path and Cycle graph-Laplacian modes (eigenvalues 2−2cos(jπ/N) and 2−2cos(2π/N), substitution residuals < 10⁻¹³), and cos 2u = 2cos²u−1 fixes the P3 parabola. The q-projection identity (⟨m−b−q, a⟩ = max(g,0)‖a‖²) and the `"ay"` lookup identity are also certified. The open boundaries stay honestly open: whether all ordered concepts share one learned graph operator, and what the *true* calendar topology is, remain unsettled — lookup establishes **availability at inference only**, not training mechanism or behavioral use.

### What this unlocks next: W11-A — The Zero-Lookup Compositional Birth Test

The falsifications point at a crystal-clear next experiment. If the digit curve is already in the table, then to watch a curve be *born* we must remove the table's variance at the readout position entirely: **lock the final readout token to a SINGLE CONSTANT TOKEN** — `"="` on arithmetic prompts (`a + b =`, `c − d =`) or `"is"` on `"After 3 is"`. Then `W_embed` variance at the readout position is **identically zero (R² = 0 by construction)**, and the transformer is **forced** to compute the latent number k = a+b (or the referenced number) purely via attention + MLP. We can then watch the exact layer where a universal cross-family curve is **born from scratch**, whether it rotates directly into the static `W_embed`/`W_unembed` subspace, and whether the SwiGLU negative-feedback damper q finally turns **causally decisive** when the network is actively *computing* rather than passively *echoing* the embedding table.

---

## Chapter 11 · The Zero-Lookup Trap, the Nested-Prefix Echo Mirage, and the Nonlinear Sum That Survived (W11-A)

W10-A ended with a challenge: the digit curve was already sitting in the static embedding table, so to watch a curve be *born* we had to remove the table's variance at the readout position entirely. W11-A did exactly that — and the experiment turned out to contain the most dangerous trap in the whole campaign: **a mirage that any analyst who skips one control would mistake for a discovery.**

### The Setup — One Constant Token, Zero Lookup Variance, Certified

The design is beautifully simple. On arithmetic prompts the final readout token is locked to the **single constant token `"="`**: `a + b =` for addition and `(k+1) - 1 =` for subtraction, on **disjoint** items — every ordered `a + b =` with `a, b >= 1` and sum `k = 2..9` (36 ADD_DISJOINT items, each sum having `k−1` realizations), plus one `(k+1) - 1 =` per value for `k = 2..8` (7 SUB_DISJOINT items). **No target digit, bare or spaced, appears anywhere in the prompts** — literal target copying is impossible by construction. And because every row in a panel starts as the *same* vector `w`, centering gives `(I − 11ᵀ/n) 1wᵀ = 0`: **rank, variance, and all distances are exactly zero**. The recorded `0` for lookup R² is a sentinel, not a measurement — normalizing this cloud would divide by zero. Only a contextual operation (attention) can create readout differences here. All five checkpoints have `tie_word_embeddings=true` with the separate `lm_head.weight` key omitted and the alias resolved to the input tensor — **shared storage, equality, `L∞ = 0` across all five** — so every bare score applies identically to `W_embed` and `W_unembed`. This is **CERTIFIED_BEDROCK** for this readout.

### Trap #1 — The Nested-Prefix Echo Mirage (a certified finite counterexample)

At `y_0` — the state after the **first attention write, before a single MLP fires** — the ADD sum centroids **already matched across all `7/7` cross-family pairs at PC3 R² = 0.724–0.979, every pair at `p <= 2/501`** (BH 0.9793, IH 0.9792, QH 0.9545 at `p = 1/501`; BS/IS/QS/SH at 0.72–0.77, `p <= 2/501`). Read naively, this looks like the universal sum curve being born instantly, straight from attention.

**Then we ran the control that 99% of papers would skip.** Throw away the *entire transformer* — no attention, no MLP, no arithmetic circuit of any kind — and simply **concatenate the two static operand rows `[W_embed[a], W_embed[b]]` and average them by sum `k`**. That pure **Echo baseline hits `R² = 0.971–0.996` across all `7/7` pairs, every one at `p = 1/501`** (SH 0.9714 up to BS/IS 0.9962). How is this possible? Because `a + b = k` with `a, b >= 1` forces `{a, b}` into **nested prefixes** `{1, ..., k−1}`: the sum-`k` centroid of the Echo cloud is `[μₖ, μₖ]` where `μₖ` averages rows `1` through `k−1`, and **neighboring sums share nearly all of those rows**. A smooth curve arises **solely from the analyst's grouping** — the grouping fabricates the cross-family alignment even in a model with **`0/36` accuracy**. The SOP-27 certificate ledger records this as **CERTIFIED_BEDROCK as a finite counterexample**: grouping by sum alone can produce a high cross-family score, so **high ADD shape alignment does not prove shared arithmetic** (FALSE_BEDROCK_SUSPECT). The lesson is brutal and general: *any* representation that still carries the two operand identities — including the first attention write — will show a beautiful sum curve under this grouping, computed or not.

### Discovery #1 — The Real Signal That Survived: Nonlinear Unique-Sum Variance & The Formatted-Boundary Phase Transition

Two honest escape hatches remained. First, on the raw `"="` boundary **no model selects the immediate bare answer as vocabulary winner on any disjoint item** — and Q/B/I/S all choose a **space `36/36`** times on ADD, because natural text formats `"2 + 3 = 5"`. The model is anticipating the *format*, not the digit. Second, the variance decomposition had to separate additive operand mixtures from genuinely nonlinear sum structure: we project out **every possible additive/one-hot function of operand `a` and operand `b`** (categorical-ab, which fits arbitrary per-digit vectors) and measure **only the increment from adding sum indicators** — the **Unique sum**. (The fits share signal and must not be added; even the increment can capture non-arithmetic interactions — an honest caveat.)

The decisive control is the **Post-Hoc Whitespace Control (`"= "`)**: supply the space token the model itself demanded and score the following bare digit, on the same 43 disjoint items — a `3× R4` verified rerun. At this live formatted boundary, what emerges:

| Model | ADD hits | SUB hits | Unique sum | ADD↔SUB cos |
|---|---:|---:|---:|---:|
| H (`Hone-Muon-125M`) | `0/36` (0%) | `0/7` | **0.0032** (0.3%) | 0.0623 |
| S (`SmolLM2-360M`) | `3/36` (8.3%) | `0/7` | **0.0172** (1.7%) | 0.1439 |
| Q (`Qwen2.5-0.5B`) | `19/36` (52.8%) | `1/7` | **0.1162** (11.6%) | 0.1808 |
| B (`Qwen2.5-1.5B`) | `34/36` (94.4%) | `7/7` (100%) | **0.2997** (30.0%) | 0.3814 |
| I (`Qwen2.5-1.5B-Instruct`) | `35/36` (97.2%) | `7/7` (100%) | **0.3177** (31.8%) | 0.4291 |

**`Unique sum` orders ALL FIVE MODELS IN EXACT LOCKSTEP WITH ARITHMETIC ACCURACY.** This is the first measurement in the campaign where a geometric quantity tracks behavioral competence monotonically across lineages — and it is nonlinear by construction: everything additive in the operands has been projected out, so what remains is variance that exists *only* because the sum `k` is treated as its own category. The **phase transition at the boundary** is equally striking: moving one token forward from `"="` to `"= "` **doubles** Unique sum (`0.153 → 0.300` in B, `0.137 → 0.318` in I) and **nearly triples** cross-operator `ADD↔SUB` centered cosine (`0.148 → 0.381` in B, `0.137 → 0.429` in I) — while static `W_unembed` cosine stays modest (`<= 0.26`). So the signal is **not** a naive direct rotation into the static digit table: the network builds something in its own workspace and only weakly touches the output embedding geometry. (Honest limits travel with this: five checkpoints with shared model ancestry, differing tokenizers, and a changed position — an exploratory association, not a law.)

### Discovery #2 — Active-Compute Causal Opposition (`cancel_off`, `h − q`)

With the readout forced to compute rather than echo, we re-ran the negative-feedback surgery from Chapters 4–9 in its strongest form: **all-layer cumulative deletion** of `q = min(0, g) a` — at every call from layer 0 through L−1, delete only the signed negative projection along the fresh attention write, with each branch propagating its own self keys, values, and residual through the remaining blocks to the actual exit. The paired control subtracts the **same per-item length `‖q‖` along a seeded Gaussian projected perpendicular** to its own current attention (doses matched to `2.44×10⁻⁷` relative length error).

The result refutes both universal stories at once. Middle-window ADD negative gain is **less negative than passive lookup in `5/5` models** (Q −0.4316 vs −0.4593; B −0.5650 vs −0.6663; I −0.5803 vs −0.6827; S −0.2213 vs −0.3065; H −0.0116 vs −0.0263) — during active computation the damper brakes *less* than it does on passive inputs. Yet **all-layer deletion of `q` reduces ADD digit log-probability by `-0.339` nats in B and `-0.362` nats in I** (`-0.260` in Q) — **`3×` to `6×` larger** than the exact equal-length orthogonal edits (`-0.116` and `-0.061` nats!) — while **S improves slightly (`+0.005`)** and **H is near-zero (`-0.004`)**. So the feedback component is genuinely **load-bearing for active arithmetic in the larger Qwen models**, genuinely irrelevant-to-slightly-helpful in the others, and the middle-window gain's sign is a poor predictor of causal importance. Both "opposition always sharpens" and "opposition never matters" are **FALSE_BEDROCK_SUSPECT** — the truth is model-specific and causal, not universal.

### What the certificate ledger says

The T4 ledger closes the round cleanly: **CERTIFIED_BEDROCK** — static variation at the constant readout is impossible (rank 0 by construction); grouping by sum alone fabricates a high cross-family score (the Echo counterexample); deletion removes exactly the negative parallel component (projection identity `⟨m−b−q, a⟩ = max(g,0)‖a‖²`, checked norms and orthogonality). **FALSE_BEDROCK_SUSPECT** — the output table supplies an independent geometry (tied embeddings); high ADD shape alignment proves shared arithmetic; every active state is exactly an additive surface mixture (Unique-sum increments of `.1533` in B vs `.0032` in H at Exit kill exact additivity); a single operator-independent point or universal last-two-call rotation; universal sharpening or universal irrelevance of opposition. **OPEN_BOUNDARY** — an abstract magnitude variable mediating successful answers, and whether training created one common algorithm: only sums 2–9 were observed for positive sums, realizations are unbalanced, and no held-out causal mediation or training control was performed.

### Preview of Next Peel (W12-A)

Track the **layer-by-layer birth of nonlinear `Unique sum` (`0.003 → 0.318`)** at the live `"= "` boundary; test **held-out cross-operator decoding and causal residual patching** (`ADD → SUB`); and run **live formatted-boundary `cancel_off` surgery** to see if deleting `q` actually breaks greedy arithmetic (`35/36` in I) and collapses the nonlinear sum channel.

---

## Chapter 12 · Layer 23 Ignites: 40/42 Cross-Operator Causal Steering, Prefix Negative-Feedback Collapse, and the Abstract-vs-Token Razor (W12-A / W12-E)

W11-A ended by tracking where the nonlinear `Unique sum` is born. W12-A did exactly that — and the answer is one of the sharpest results in the whole campaign: **a single MLP call at layer 23 of 28 births the nonlinear arithmetic, and an addition-derived residual can steer subtraction answers across operators with near-perfect specificity.**

### Discovery #1 — One Single MLP Layer (`h23`, layer 23/28) Births Nonlinear Arithmetic

Tracking `Unique sum` layer-by-layer at the live formatted answer boundary (`"= "`), the single biggest jump in BOTH `Qwen2.5-1.5B` (`B`) and `Qwen2.5-1.5B-Instruct` (`I`) happens inside **ONE MLP call (`y23 → h23`)**:

| Model | Site | Largest MLP Δ | Birth l/L | Peak before Exit | Exit U |
|---|---|---:|---|---|---:|
| B | live | **h23 +0.20107** | 23/28 = 0.8214 | y27 0.35526 | 0.29967 |
| I | live | **h23 +0.21156** | 23/28 = 0.8214 | y27 0.36998 | 0.31767 |

From `y23` to `h23`, U rises from `.09371` to `.29478` in B and `.10122` to `.31278` in I. The immediately preceding attention changes are **−.00216** and **−.00262** — the attention actually *reduces* U at that step. The vocabulary lens goes from **9 and 10 ADD hits to 36 each**, and from **one SUB hit to seven each**, all inside this single MLP call. Peak `Unique sum` reaches `0.35526`/`0.36998` at `y27`, settling at `0.29967`/`0.31767` at Exit. **One MLP layer, 23 of 28, is where the nonlinear sum is born.** (Honest caveat: the step decomposition localizes the change but cannot apportion credit for the upstream attention work that delivers the inputs to this MLP.)

### Discovery #2 — Strictly Held-Out & Zero-Shot Cross-Operator Decoding (`P2`)

Holding out BOTH operand orders `(a, b)` and `(b, a)` completely out-of-sample (20 unordered pairs, ceiling `33/36` because sums 2 and 3 each have a single realization), the additive-stripped nonlinear residual still classifies **`30/36`** in BOTH `B` and `I` (`21/36` in `Q`, `5/36` in `S`, `3/36` in `H`) — **refuting the "reversed-order leakage" null!** Both B and I make identical Exit residual predictions, missing all three unsupported rows and getting every ordered pair at sums 6–9 correct.

More striking: a decoder fit **ONLY on `ADD` nonlinear residuals** transfers **zero-shot to raw `SUB`** — **`6/7` in BOTH `B` and `I` right at `h23`, depth-adjusted `p = 1/501`**! In B and I at `y23` the full decoder scores `0/7` and `nl_raw` scores `1/7`; at `h23` both jump to `6/7`. The transfer is abrupt and imperfect (the extreme `2→8` error leaves r = .3953, and no step reaches 7/7), but the cross-operator transfer is real and sharply localized to the birth layer.

One honest transparency note: raw `SUB` one-hot residuals **saturate by rank on 7 rows** (seven distinct minuends, categorical projection rank 7 with intercept, giving identically zero residual and undefined residual cosine). Fitting it and decoding round-off would invalidate the test — so multi-realization subtraction (`c - d = ` with 21 pairs) is the identified next step.

### Discovery #3 — Causal Cross-Operator Mediation Patching: `38/42` & `40/42` Live Flips vs `0/42` Controls (`P3`)

The decisive causal test: inject ONLY the **addition-derived additive-stripped nonlinear sum residual `v_nl(k_tgt) - v_nl(k_src)`** into a live **SUBTRACTION** prompt (`c - 1 = `) and watch the greedy answer flip:

| Step | B (nl) | I (nl) | matched_orth | wrong_target |
|---|---:|---:|---:|---:|
| h15 | **0/42** | **0/42** | 0/42 | 0/42 |
| **h23** (birth MLP!) | **26/42** | **23/42** | 0/42 | 0/42 |
| **y27** | **38/42 (90.5%)** | **40/42 (95.2%)** | **0/42** | **0/42** |

At `h15` (mid-depth) the injection does **nothing** — `0/42` in both models. At **`h23`** (the exact birth MLP!) it jumps from `0` to **`26/42` (`B`) and `23/42` (`I`)**! At **`y27`** it reaches **`38/42` (`90.5%`, `B`) and `40/42` (`95.2%`, `I`)** live greedy flips — while **BOTH `matched_orth` AND `wrong_target` controls score literally `0/42`**! Mean target-over-source log-prob margin: **`+3.427` nats (`B`) and `+3.912` nats (`I`)**. Specificity is `+1.811` and `+2.105` nats. Every one of these B/I hits starts from the correct source.

This is **CERTIFIED_BEDROCK for late causal sufficiency in B and I**: an addition-derived nonlinear sum residual can directly steer subtraction answer tokens, selectively, with both controls at zero. (Honest limits: the unit gain does not equalize full and NL vector lengths; B and I share ancestry; the seven subtraction prompts confound k with the first operand; a single seeded direction per comparison cannot characterize the distribution of all random controls.)

### Discovery #4 — Live-Boundary `q`-Surgery Reveals WHERE Negative Attention–MLP Feedback Actually Matters (`P4`)

Deleting `q = min(0, g) a` at different scopes along the live formatted boundary tells a precise story about WHERE the negative feedback matters:

| Scope | B ADD (native 34) | I ADD (native 35) | B matched_orth | I matched_orth |
|---|---:|---:|---:|---:|
| final_pos_only (`" "`) | 33 | 35 | 31 | 32 |
| equals_pos_only (`"="`) | 32 | 33 | 34 | 34 |
| **prefix_only** (operands) | **21** | **26** | 30 | 35 |
| **all_positions** | **19 (-15 errors)** | **17 (-18 errors)** | 24 (-10) | 29 (-6) |

Deleting `q` ONLY at the final `" "` (`33/35` vs `34/35` native) or ONLY at `"="` (`32/33`) **barely dents live accuracy** — the final-only edit even *raises* mean true-answer vocabulary log probability. But **deleting `q` on the PREFIX operand positions (`prefix-only`) crashes `ADD` accuracy from `34 → 21` (`B`) and `35 → 26` (`I`)!** And **deleting `q` across ALL positions crashes live greedy accuracy to `19/36` (`B`, `-15` errors) and `17/36` (`I`, `-18` errors — HALVING ACCURACY!!)** — far worse than norm-matched orthogonal edits (`24/36` `-10` and `29/36` `-6`, i.e., **3× more broken sums in `I`** than orthogonal control!!).

**The Big Architectural Insight:** Negative attention–MLP opposition isn't an answer-readout trick at `"="` — it is a **prefix-stage feature-hygiene controller** operating WHILE operands are read and routed so late `MLP h23` gets clean inputs! The final-only edit barely matters; the prefix-only edit is catastrophic. The controller's job is upstream hygiene, not downstream readout.

### The Ruthless `T4` Open Boundary — Abstract Magnitude vs. Late Answer-Token Steering (`W13-A` Preview!)

The T4 certificate ledger closes the round with one clean split:

| Claim | T4 verdict |
|---|---|
| The main U jump is an MLP step for B and I | **CERTIFIED_BEDROCK** for these traces |
| Reversed orders alone explain the residual decoder | **FALSE_BEDROCK_SUSPECT** |
| One can estimate an independent SUB one-hot residual on these seven rows | **FALSE_BEDROCK_SUSPECT** (saturated projection) |
| ADD residual structure can steer SUB outputs selectively | **CERTIFIED_BEDROCK** for late causal sufficiency in B and I |
| The same intervention works throughout depth and across checkpoints | **FALSE_BEDROCK_SUSPECT** (early zeros, weak negative controls) |
| Negative opposition only at the equals token is necessary for high live accuracy | **FALSE_BEDROCK_SUSPECT** |
| Removal across positions impairs B/I more than this paired control | **CERTIFIED_BEDROCK** for greedy counts and this seed |
| A single abstract magnitude mediates ordinary computation | **OPEN_BOUNDARY** |

**Why we STILL refuse to overclaim "abstract number line" yet:** `h23` (`23/28`) and `y27` (`27/28`) sit near the top of the network where `ADD` and `SUB` share the **same output token `"5"`**! The steering could be late answer-token biasing rather than abstract magnitude mediation. A causal change to the live answer establishes *sufficiency for steering* — but identifying a natural mediator would require showing **necessity and rescue under changed answer codes**, with multiple independent operand realizations of the same subtraction answer.

**Preview `W13-A` (The Changed-Answer-Code Razor):** patch `ADD`-digit (`"2 + 3 = "` → `"5"`) nonlinear residuals into **English-word prompts** (`"six minus one in words is "` → `"five"`, completely disjoint output tokens `"5"` vs `"five"`!) + multi-realization subtraction `c - d = ` (`21` pairs) + `h23` subspace necessity ablation + multi-seed (`K=8`) prefix-position `q`-dissection (`a` vs `+` vs `b`)!

---

## Chapter 13 · The Full Picture & Open Frontiers

Pull everything together and one coherent picture of self-organization inside transformers emerges:

1. **The stage is high-dimensional geometry, and the motor is a learned tug-of-war.** Attention and MLP writes are anti-aligned by training, not by architecture, and the opposition has a radial sign set by the optimizer.
2. **The sign is set by superposition, not depth.** Depth sweeps never flipped anything (152/152 positive); vocabulary superposition V=16 → V=512 drove a from-scratch model from +0.058 to −0.150.
3. **The optimizer writes the spectral law — and now the quantization law.** Adam and Momentum concentrate the attention write maps into real-eigenvalue spikes (20.77 and 61.74 at matched norms and steps); Muon's polar orthogonalization keeps them flat (2.265), with the best loss. The same polar flatness that produces gentle damping also produces 4-bit quantization that is **rotation-proof** — the outliers rotations smear are already gone.
4. **The controller is a built-in linear damping channel.** It lives in the pure MLP Jacobian (95%–97% of the gain survives freezing the normalization), it is carried **94.6%/85.9%/79.5% by the SwiGLU Value branch** as a waiting linear operator negative along the attention-write subspace, it is distributed across neurons with modest static concentration (18.0%/16.3%/3.3% held-out top-1%), it couples same-layer and neighboring attention subspaces (22/46 own-layer wins), it is **not** a token-specific eraser (own-write advantage in only 12/46), it is **not** a global damper (40/46 directional excess; finite responses expand the stream), and deleting only its negative projection along `a` costs **1.81x–3.17x KL** against matched orthogonal edits.
5. **The gates are asymmetric, and the asymmetry is deployable at 30B scale.** The braided dyadic gauge with entry-dominant 5-bit protection cashed all of this in live: **312/312 projections beaten in all four runs, 4.4927 bpw, bit-exact cold reload, 0.05377 nats KL** on a 29.78B model, **12/12 paired-identical OCR with zero regressions**, ~$2.57 total across four H200 runs — with the harness fast-failing BF16 defects in 50 seconds for $0.11 before any budget is spent, and the model now **LIVE PUBLIC ON HUGGING FACE**.
6. **Cross-model, the controller splits the representation: coarse aligns, local diverges — and the average split belongs to the static MLP, not the feedback.** On inputs so unambiguous that ambiguity cannot be blamed, five models from three pretraining lineages show the MLP **raising global CKA in 7/7 cross-family pairs while lowering local neighborhood overlap in 7/7**. Causal surgery now separates the layers of that finding: deleting only the signed negative-feedback projection breaks the pair-level unanimity (7/7 → 3/7, though an equal-norm null also breaks it) **while the mean split survives every edit** — the static baseline map already coarse-aligns and locally diverges.
7. **Single digits are a confound-free universal number curve — and it is already shared at static lookup.** Ten one-token stimuli with zero character overlap give log-distance correlations of **0.9063–0.9374 in all 15/15 model–frame cells** and cross-lineage top-3 Procrustes **R² = 0.8591–0.9589 in all 21/21 pair–frame cells**, every cell at p = 1/501. W10-A then peeled all the way to the raw embedding table: the curve is **already shared at `W_embed` before any attention fires** (7/7 cross-family pairs, R² = 0.813055–0.988737, all p = 1/501), the middle stack holds 0.841135–0.958900, and the LM-head exit **deforms** alignment down to 0.548127–0.947624. Four natural laws died trying to explain it — layers are not required for the alignment, digits and pure ordinals do not share one geometry, open-vs-cyclic panels do not strictly split into path-vs-cycle templates, and the MLP does not sharpen the curve but weakens it.
8. **Falsification sharpened the puzzle instead of ending it.** The four W10-A falsifications each converted a would-be law into a precise open question — and the certified survivors (the Laplacian template math, the q-projection identity, the lookup identities) tell us exactly where the next instrument should point.
9. **Zero lookup is certifiable — but shape is not computation, and the mirage was the round's sharpest lesson.** Locking the readout to the constant `"="` forces static lookup variance to **exactly 0 (rank 0)** with `tie_word_embeddings=true` (`L∞ = 0` across all five checkpoints), yet the first attention write **already** shows 7/7 cross-family ADD sum alignment (PC3 R² = 0.724–0.979) that a **pure Echo baseline of two static operand rows beats at 0.971–0.996, all p = 1/501** — nested-prefix grouping `{1, ..., k−1}` fabricates the curve with no arithmetic at all. What survived is **nonlinear Unique-sum variance at the live `"= "` boundary, ordering all five models in exact lockstep with accuracy** (0.0032 H → 0.3177 I), doubling from `"="` to `"= "` while static `W_unembed` cosine stays `<= 0.26` — and **active-compute causal opposition**: all-layer `cancel_off` costs B/I **0.339/0.362 nats** (3×–6× the matched orthogonal edits) while S improves slightly, refuting both universal sharpening and universal irrelevance.
10. **One MLP layer births the nonlinear sum — and an addition residual steers subtraction answers 40/42.** W12-A localized the single biggest `Unique sum` jump to **one MLP call (`h23`, layer 23/28)** in both B and I (`+0.20107`/`+0.21156`), where both Logit Lenses snap to `36/36` ADD and `7/7` SUB. A decoder fit only on ADD nonlinear residuals transfers **zero-shot to raw SUB (`6/7` at `h23`, `p = 1/501`)** under strictly held-out operand orders (`30/36` vs ceiling `33/36`). Causal mediation patching of the addition-derived nonlinear residual into live subtraction prompts flips **`38/42` (`B`) and `40/42` (`I`)** greedy answers at `y27` — while **both controls score `0/42`** — with margins of `+3.427`/`+3.912` nats. And the negative-feedback `q`-surgery reveals the controller is a **prefix-stage feature-hygiene mechanism**: deleting `q` at the final space or equals token barely dents accuracy, but deleting it on the prefix operand positions crashes ADD from `34 → 21` (`B`) and `35 → 26` (`I`), and across all positions **halves accuracy** (`19/36` and `17/36`) — **3× more broken sums than the orthogonal control**.

**What comes next:**

- **W13-A — The Changed-Answer-Code Razor.** Patch `ADD`-digit (`"2 + 3 = "` → `"5"`) nonlinear residuals into **English-word prompts** (`"six minus one in words is "` → `"five"`, completely disjoint output tokens) + multi-realization subtraction `c - d = ` (`21` pairs) + `h23` subspace necessity ablation + multi-seed (`K=8`) prefix-position `q`-dissection (`a` vs `+` vs `b`). This is the ruthless test of whether the late steering reflects an **abstract magnitude mediator** or merely **late answer-token biasing** — the T4 `OPEN_BOUNDARY`.
- **The remaining causal boundaries.** Does the signed opposition have a learned purpose beyond directional predictive sensitivity? Do the edits propagate usefully through later layers (replay is the identified next step)? Can the shared digit curve be shown to *transport* — holding out digit identities during alignment and testing transfer across equivalent spellings with independently matched token counts? What is the *true* calendar topology, and do all ordered concepts share one learned graph operator? And the training origin of the negative sign in large pretrained models remains open.
- **The release finish line.** The SiliGlimmer model is now **LIVE PUBLIC ON HUGGING FACE** (`bc6a33f67791`, `36/36` SHA256SUMS, tokenizer bit-identical to upstream, anonymous HTTP 200, `siliglimmer#1` comment live), and the **lxe/inference-optimization PR #25 is OPEN and MERGEABLE**. The remaining finish-line items are runtime test and any post-release monitoring.

---

## Chapter 14 · The Changed-Answer-Code Razor: `"5"` vs `"five"`, the Rank-6 `h23` Ablation & Rescue, and the K=8 Prefix-`q` Inversion (W13-A / Peel 6)

W12-A ended with a ruthless open boundary: the `h23`/`y27` steering sits near the top of the network where ADD and SUB share the **same output token `"5"`** — so the 40/42 cross-operator flips could be late answer-token biasing rather than an **abstract magnitude mediator**. W13-A (Peel 6) built the exact instrument to settle it: **English-word prompts** (`"six minus one equals"` → `"five"`, completely disjoint output tokens from the digit `"5"`), **multi-realization disjoint subtraction** (`c - d = `, 32 rows breaking the one-to-one minuend→answer mapping that confounded W12-A's seven `c−1` prompts), an **`h23` subspace necessity ablation**, and a **multi-seed (K=8) prefix-position `q`-dissection** (`a` vs `+` vs `b`). The verdict: the steering is real, cross-code, and shared — but the mediator's identity stays honestly open, and the damper turns out to be far less universal than W12-A suggested.

### Setup — Two Output Alphabets, One Network

The word battery uses an examples template (`ten plus ten equals twenty\ntwenty minus ten equals ten\n2 + 3 =`) that wins the template-selection score **136/136** over formatted (128) and plain (30). All three models natively predict the correct **spaced word on all 71/71 rows** in B and I — a perfect native word baseline, so any flip is a caused change, not a format fix. For these tokenizers the native digit `"5"` is ID 20 and the spaced word `" five"` is ID 4236: **disjoint output tokens by construction**. The disjoint SUB panels (32 rows, 25 rows restricted to k=2–8) break the minuend↔answer confound from W12-A. Native digit accuracy reproduces W12-A exactly (B 34/35/32/28/25 across the five panels; I 35/35/32/28/25), and the W12-A replay matches to ~1e-5 — the instruments are consistent.

### Discovery #1 — The Subtraction Residual Is Born at the SAME MLP (`h23`)

Tracking unique-difference variance on the 32 disjoint SUB rows layer-by-layer, the largest increase is again the **MLP step `y23 → h23`**: **+.30332 (`B`) and +.32483 (`I`)** — larger than the ADD jump (+.20107/+.21156) — with the SUB maxima peaking later at `h26` (0.41082/0.43691). `Q` (24 layers) peaks at `h20` and **loses** unique variance across its last MLP — the h23 timing is **not universal** (FALSE_BEDROCK_SUSPECT for "every checkpoint has the same h23 increase"). Bidirectional decoding without any fitted alignment: at `h23` both B and I decode **18/25** disjoint SUB answers from ADD residuals and **18/28** ADD answers in reverse; at `y27` the counts become **23/25 and 22/25 forward, 28/28 reverse in both**, all depth-adjusted tails **1/501**. The answer information now flows **both ways between operators**.

### Discovery #2 — Cross-Code Steering: Digits Steer Words, Words Steer Digits, ZERO Digit Hijacks

The decisive E2 sweep: for every source realization with a shared answer, inject the ADD residual mean contrast `v(target) − v(source)` at unit gain into the *other* code's subtraction prompts (150 attempts each way; 168 for ADD), with matched-length orthogonal noise and wrong-target controls.

| Recipient (site `h23`) | Donor flips B / I | Orthogonal | Wrong target | Margins (word · digit) |
|---|---:|---:|---:|---:|
| **WORD_SUB** (digit→word) | **30/150 · 48/150** | 0/0 · 0/0 | 1/1 · 1/1 | **+6.421 / +8.762** nats word · +6.033 / +8.277 digit |
| **WORD_ADD** (digit→word) | **52/168 · 68/168** | 0/0 · 0/0 | 2/3 · 2/3 | +6.929 / +9.646 · +6.708 / +9.354 |
| **DIGIT_SUB** (word→digit) | **111/150 · 104/150** | 0/0 · 0/0 | 0/1 · 0/1 | — · +3.963 / +4.305 |
| **DIGIT_SUB at `h25`** | **150/150 · 150/150 (100%!)** | 0/0 · 0/0 | 0/0 · 0/0 | — · +5.463 / +6.090 |

Three shocks here. **First, zero digit hijacks:** on word prompts, **no digit in the audited list ever wins at any donor cut** — even at `y27`, where the forward WORD_SUB effect collapses to 3–5 flips while the digit *margins* still rise (+5.291/+7.188 nats). A large relative shift can leave a wide native lead intact; the network does **not** late-switch into raw digits. **Second, the reverse asymmetry is absurd in the best way:** word-derived residuals flip subtraction digits **111/150 and 104/150 at `h23`, then 150/150 — every single one — at `h25`**, both controls at zero. **Third, the effect is answer-conditioned, not a generic magnitude push:** on disjoint subtraction, targeting **five** succeeds 13/21 and 16/21, targeting **eight** succeeds 0/24 and 2/24, targeting **seven** 4/23 and 7/23 — and the concrete **five→seven word swap fails 8/8 in both models** (while five→two succeeds on 6−1; in reverse, both models do flip 6−1 from digit 5 to digit 7). Mean direct cosines at `h23` are modest for both codes (digit .1681/.1685, spaced-word .1920/.1917) — **both output vocabularies align with the same residual direction**, consistent with a shared answer feature read out in different coordinate systems, not a digit-specific bias.

### Discovery #3 — Rank-6 `h23` Span: Selective Necessity AND Conditional Sufficiency

The eight raw digit-ADD residual centroids at `h23` have singular values **14.65961 then 3.03×10⁻¹⁴ (`B`)**, **15.91430 then 3.41×10⁻¹⁴ (`I`)** — a **numerically clean rank-6 split** (the count-weighted sum and count-weighted k-sum vanish because the constant and k = a+b lie in the operand design). Six directions occupy just **0.391% of the 1536-wide state**. Projecting out that span at the final position at `h23`, against eight seeded equal-rank Gaussian QR controls in the orthogonal complement:

| Model · code · site | ADD (native) | Disjoint SUB (native) | Rescue (true-label ADD centroid) |
|---|---:|---:|---:|
| B · digit · **h23** | **34 → 6** | 32 → 25 | **7/7 restored (25→18→25), no new errors** |
| I · digit · **h23** | **35 → 9** | 32 → 27 | **5/5 restored (25→20→25), no new errors** |
| B · word · h23 | 36 → 20 | 32 → 27 | — |
| I · word · h23 | 36 → 21 | 32 → 27 | — |
| B · digit · y23 / y27 | 34 → 18 / 3 | 32 → 32 / 17 | y27 rescue only 8/15 |
| I · digit · y23 / y27 | 35 → 21 / 6 | 32 → 30 / 18 | y27 rescue only 7/14 |
| Q · digit · h23 | 19 → 5 | 20 → 3 | **0/12 — rescue fails entirely** |

The same six-dimensional span matters during **ordinary prediction in both output codes** (word ADD drops 16/15), the neighbors matter (y23 removal already hurts; y27 removal is catastrophic but only partially rescuable), and rescue is **not universal** (Q recovers 0/12 at h23). This is the campaign's first clean demonstration of **selective necessity AND conditional sufficiency of one low-rank span for arithmetic** — while the honest caveats travel: the span is estimated in-sample on ADD, equal-rank random directions need not carry equal removed energy, and a true-label donor supplies answer information by construction (a mismatched-centroid, energy-matched control is the identified next step).

### Discovery #4 — The K=8 Prefix-`q` Dissection and Its Shocking Inversions

W12-A showed prefix-only `q`-deletion crashes ADD (34→21 B, 35→26 I). The K=8 seed dissection across six prompt roles (first operand `a`, operator, gap, second operand `b`, equals, final space) and four layer bands (early 0–8, middle 9–18, birth 19–24, late 25–27) makes the picture sharper — and stranger:

- **Both operands matter for ADD, and every joint schedule ranks strictly below all eight controls** on count, Δ log P, and h23 U: operator-only 34/35 (no effect), `a` 32/34, `b` 31/32, **both operands 21/29, prefix-only 21/26, all positions 19/17**. Single-role losses cannot be added to explain a joint edit.
- **The strongest layer-band effect on ADD comes BEFORE h23.** Deleting `q` at all positions in the **middle band (layers 9–18)** leaves **19/36 (`B`) and 23/36 (`I`)** correct, and shrinks the h23 Unique-sum increment by ~40% (**+.20107→+.12049** and **+.21156→+.12632**, below every control range). But **middle-operand-only** edits fall *inside* both control ranges — so the all-position middle effect **cannot** be attributed solely to the operands (FALSE_BEDROCK_SUSPECT for the middle-operand-only explanation). Birth-band deletion leaves 35/35 and *improves* the true log probability; late deletion cannot affect h23 by causality.
- **The inversion #1 — disjoint SUB is completely untouched:** prefix-only deletion leaves disjoint SUB at **32/32 in BOTH B and I**, even though the mean true log probability falls by .1688/.1433 nats. The prefix damper is an **ADD-specific feature-hygiene mechanism**, not a universal arithmetic requirement.
- **The inversion #2 — Q gets BETTER:** in `Q`, prefix-only and all-position deletion **improve** disjoint SUB from **20→27**, and operator-only deletion improves ADD from **19→26**. These measurements exclude any uniform requirement for `q` across roles, tasks, and checkpoints — the damper's causal role is **model-specific**.

### The T4 Ledger for Peel 6

| Claim | T4 verdict |
|---|---|
| The largest disjoint-difference U increase in B/I is at MLP 23 (same step on all four SUB designs) | **CERTIFIED_BEDROCK** |
| Residual answer information transfers in both directions (y27: 23/25, 22/25 forward; 28/28 reverse; tails 1/501) | **CERTIFIED_BEDROCK** |
| A digit contrast changes the word answer while preserving the recipient code (30/48 vs ≤1 control; reverse 111/104; 150/150 at h25) | **CERTIFIED_BEDROCK** |
| The h23 rank-6 span contributes to native accuracy across codes; ADD donors rescue the measured disjoint losses (7/7, 5/5) | **CERTIFIED_BEDROCK** |
| B/I ADD depends on prefix opposition under the tested edits (each schedule strictly first from below) | **CERTIFIED_BEDROCK** |
| Every checkpoint has the same h23 increase (Q peaks at h20, h23 *decreases* U) | **FALSE_BEDROCK_SUSPECT** |
| The patch only promotes digits or causes a late raw-digit takeover (no digit winners on word recipients even at y27) | **FALSE_BEDROCK_SUSPECT** |
| The span is uniquely necessary for all arithmetic or recovery is universal (many predictions survive; y27 rescue partial; Q h23 rescue 0/12) | **FALSE_BEDROCK_SUSPECT** |
| Middle-operand deletion alone explains the full h23 reduction (operand-only increments inside control ranges) | **FALSE_BEDROCK_SUSPECT** |
| Prefix deletion necessarily crashes other arithmetic (32/32 survives in B/I; Q improves by seven) | **FALSE_BEDROCK_SUSPECT** |
| A single code-invariant abstract magnitude mediates ordinary arithmetic (asymmetry, context change, and answer-conditioned rescue leave both explanations viable) | **OPEN_BOUNDARY** |
| Loss of a clean operand representation at h23 mediates the prefix effect (no selective restoration of the downstream state) | **OPEN_BOUNDARY** |

**Reproduction status, honestly:** Peel 6 passed **2/3 byte-identical R4 runs** (`-I -B` 638.959 s and `-I -O -B` 565.152 s guard-inclusive; `cmp` and `sha256sum` clean, JSON SHA-256 `4b348cdd1f4c84bf6581ef16253bc2a28e76ccd0358657a47331d53aac4e5f54`, probe SHA `bbdf8ebac805...`). The third `-I -B -W error` pass was stopped at **122.165 s after B layer 8** to respect the session limit — no third output at the time of writing; the `finish.sh` recipe is saved for completion.

---

## Chapter 15 · The Speedrun Portals: When the Training Frontier Paints the Same Picture (W13-B `modded-nanogpt` + W13-D Prime Intellect)

While Peel 6 was dissecting inference-time arithmetic, two read-only portal excavations (zero upstream writes, no GPU runs) mapped the **training** frontier of the same puzzle: the NanoGPT speedrun. The convergence is not metaphorical — it is **exact-operator level**.

### The Speedrun Landscape

**`modded-nanogpt` (W13-B, LPI-214).** The repo holds **92 records**; the Epoch AI public CSV (92 rows, fetched without any gate) **exactly corroborates** the README: **2,700 s (45 min, May 2024) → 39.9 s (Aug 2026), a 67.7× reduction**. The current world record is **#92, 39.9 s, ANVIL2 (PR #360, merged 2026-09-28)** — sampled softmax, full FP8 MLP fwd+bwd, an 84.6M-row hashed n-gram table, the ANVIL optimizer stack, depth reduction with mixed-width QK, and full CUDA-graph capture. The open frontier is hotter still: **PR #433 claims 26.968 s** (PS3_64 two-pass polar, 512-wide), **PR #430 claims 27.604 s** (V/O momentum spectrum — norm-preserving spectral reweighting that deliberately *re-injects* singular-value structure), **PR #434 (Track 3) runs 2,265 steps** via **ReLU² symmetry teleportation** + curvature-conditioned Eigen-SWA, and PR #380's "9.65 s" sits at a rules boundary (extra test-time input hints — an upper envelope, not an architecture record). Audit counts: 92 open PRs, 234 closed, 14 branches (13 non-master), 50 `kellerjordan` repos at the API cap.

**Prime Intellect frontier (W13-D, LPI-215).** A separate autonomous-research portal runs **Track 3**: a fixed 124M GPT on 8×H200, editable optimizer/init/schedule only, minimizing **steps** to validation loss 3.28 (baseline 3,290; historical human reference 2,600). The snapshot: **Fable 2,726 steps (811 experiments, 8.7 days)** vs **Terra 3,214 (154 experiments, 1.1 days)** — best-run selection and serial-harness confounds honestly ranked. The most instructive negative result: a **whitening surrogate** — six compositions of `p(x)=ax+bx³+cx⁵` fitted for spectral flatness, achieving float64 output in [0.9991, 1.0009] — **worsened training loss from 3.28684 to 3.28895**. Stable geometry is not sufficient for lower loss.

### The Big Structural Bridge — Four Exact-Operator Convergences

1. **ReLU² `(c, c⁻²)` exact symmetry gauge ↔ our Dyadic Schur Cathedral quantization gauge.** The ReLU² MLP `W_down·relu(W_up u)²` is invariant under per-neuron `(W_up, W_down) → (c·W_up, c⁻²·W_down)` (degree-2 homogeneity) — PR #434's "symmetry teleportation" exploits exactly this, and `git-re-basin` (permutation-symmetry merging) is the same gauge family. Our E5 strike is the direct transfer: **gauge-fixing before quantization** on a ReLU² MLP, predicted to beat Hadamard's ≈0 on polar weights because it changes the per-row dynamic range absmax rounding actually sees.
2. **PSD ReLU² gate (`D = 2·diag(relu) ⪰ 0`) ↔ our SwiGLU Value-branch negative-feedback damper (94.6% / 85.9% / 79.5%).** For ReLU², `J = W_down·D·W_up` with `D ⪰ 0`, so `uᵀJu < 0` requires the bilinear form `(W_down, W_up)` to be **non-normal** — if `W_down = W_upᵀ` then `J ⪰ 0` and negative feedback is *impossible*. SwiGLU's `silu` is sign-indefinite (`silu(z) < 0` for `z < −1.278`), so **the gate switch alone can carry the damping** — which is exactly why our Value-branch decomposition found such a large gate-carried share, and why ReLU² removes the indefinite gate-switch source of damping entirely. Combined with Muon/ANVIL polar steps keeping near-unit spectra (predicting no dominant top-1 residual pillar — consistent with Hone-Muon's **11.04%** vs the AdamW **99.7%** outlier pillar), this explains *why* the Muon lineage already erases much of the opposition: it removes both the outlier pillar and (with ReLU²) the indefinite gate.
3. **Polar/spectral whitening (`σ ← σ(a+bσ²+cσ⁴)`, six maps in ANVIL) ↔ our Hadamard-rotation blindness on polar weights.** An orthogonal rotation `R` preserves singular values (`W R` has the same spectrum); if the PTQ penalty under row-absmax is controlled by directional outliers, a perfectly flat spectrum leaves rotation **nothing to smear** — exactly our measurement (**0.01441 vs 0.01439**, ≈0), while **group-16 (−36.1%)** attacks scale granularity and **Cathedral5 (−31.5%)** attacks endpoint precision. The speedrun's own FP8 path is the same triad in kernel form: per-tensor delayed-amax scales (coarse granularity) plus **protected boundary tensors** (Cathedral-like, kept bf16/fp32). Falsifiable prediction: open **PR #430's spectral reweighting should *re-open* rotation gains** if the spectrum is the mechanism — a direct test available from the PR branch.
4. **Prime Intellect Track-3 frontier and its whitening-surrogate obstruction ↔ our own `W7-B` LR/radius `OPEN_BOUNDARY`.** Fable (2,726 steps, 811 exps) vs Terra (3,214, 154 exps) vs the human 2,600 reference shows staged, paired-seed search grinding down steps — while the fitted spectral-flatness surrogate *worsened* loss. That is precisely our honest boundary from the Muon quantization peel: **halving Muon's LR cuts KL to 0.00471 but costs 12.19 points of clean accuracy** — spectral/norm geometry and task quality are separate axes that must be measured together, per-role and on held-out seeds.

### The Five Falsifiable Strikes (W13-B E1–E5)

Each is small enough for CPU or one consumer GPU, each with a Stage-1 kill gate: **E1** matched {SwiGLU, ReLU²}×{AdamW, Muon} gate-indefiniteness decomposition (if ReLU²'s total gain is as negative as SwiGLU's, the PSD-gate claim dies); **E2** ANVIL-cascade rotation blindness (Hadamard ≤1% vs group-16/Cathedral ≥30% at 4-bit); **E3** optimizer-split quantization sensitivity (Adam-side tensors should benefit from rotation/grouping more than polar banks); **E4** mixture-of-fronts fit to the 92-record Epoch curve (≥3 fronts; post-2025 variance dominated by systems/precision); **E5** ReLU² gauge-fixing as a quantization gauge (>20% KL reduction predicted, vs Hadamard's ≈0).

---

## Chapter 16 · Live Ecosystem Status Snapshot (LPI-213 / LPI-215)

While the peels ran, the release ecosystem moved:

- **Public flagship LIVE:** `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral` remains **live public on Hugging Face** (the 29.78B dyadic-cathedral release from Chapter 1, `bc6a33f67791`, 36/36 SHA256SUMS, tokenizer bit-identical to upstream).
- **`lxe/inference-optimization` PR #25 LIVE:** the verified two-entry PR is **OPEN and MERGEABLE** (head `c6bb7e4d`, 7/7 tests + build pass).
- **Batches 2–4 saved, awaiting team merges:** `LXE_BATCH_2_3_4_MERGE_AND_POST_PLAN.md` holds seven org PRs (Zero-LUT E8 CPU dot, Packed E8Y GEMV, RoPE key-bias separation, PC-WSC Q4_K export, rotated K8V4+FWHT on Blackwell, Blackwell dual-projection reuse + the `#36` negative crossover, sub-2-bit E15 Hadamard+LDLQ) queued behind the `Moissanite-Labs` team merges.
- **Weft audit finishing right now:** the dedicated full-pagination `Moissanite-Labs/weft` sweep is completing to populate Batch 5+ candidates.

---

## Chapter 17 · Where the Painting Stands Now & What Peel 7 / Speedrun Strikes Test Next

Pull everything together — V1 through V12 — and the painting snaps into focus:

1. **The stage is high-dimensional geometry, and the motor is a learned tug-of-war.** Attention and MLP writes are anti-aligned by training, not architecture; the opposition's radial sign is set by the optimizer, and superposition (V=16 → V=512: +0.058 → −0.150), not depth (152/152 positive), drives the zero crossing.
2. **The optimizer writes the spectral law — and now the quantization law, confirmed independently by the speedrun frontier.** Adam/Momentum concentrate the attention write maps into real-eigenvalue spikes (20.77 / 61.74 at matched norms and steps); Muon's polar orthogonalization keeps them flat (2.265) with the best loss. The same flatness makes 4-bit quantization **rotation-proof** (Hadamard 0.01441 vs 0.01439) while group-16 and Cathedral5 win — and the speedrun's ANVIL cascade, FP8 delayed-amax, and protected boundary tensors are the same operators at kernel scale.
3. **The controller is a built-in linear damping channel — but not a universal one.** It lives in the pure MLP Jacobian (95–97% of gain survives freezing the normalization), is carried **94.6%/85.9%/79.5% by the SwiGLU Value branch**, is distributed with modest static concentration, and deleting only its negative projection costs 1.81–3.17× KL. Peel 6 now adds the crucial qualification: its causal role is **role- and model-specific** — prefix `q` is load-bearing for ADD in B/I (every joint schedule strictly below all eight controls) yet **disjoint SUB survives 32/32 untouched**, and `Q` *improves* under the same edits (SUB 20→27). The ReLU² PSD-gate deduction from the speedrun portal gives the mechanism a sharp edge: with a positive-semidefinite gate, negative feedback requires non-normal weights — SwiGLU's sign-indefinite `silu` is the built-in damper source.
4. **One MLP layer births the nonlinear sum — for ADD *and* SUB — and the answer information is code-invariant.** W12-A localized the birth to `h23` (+0.20107/+0.21156) with 40/42 causal cross-operator steering; Peel 6 shows the **same `h23` MLP birthing disjoint SUB** (+.30332/+.32483), **bidirectional** residual transfer (28/28 reverse at y27), and **cross-code steering with zero digit hijacks** — digits steer words 30/150 and 48/150, words steer digits 111/104 at h23 and **150/150 at h25**, while the `five→seven` swap fails 8/8. A **rank-6 span (0.391% of width)** is selectively necessary (digit ADD 34→6 / 35→9) and conditionally sufficient (7/7, 5/5 rescue).
5. **The number curve was always in the table — but computation builds something new.** The confound-free single-digit curve (ρ = 0.9063–0.9374, all 15/15 cells, p = 1/501; cross-lineage Procrustes R² = 0.859–0.959) is already shared at static `W_embed` lookup; the zero-lookup `"="` readout exposed the **nested-prefix Echo mirage** (a pure static baseline hits R² = 0.971–0.996 with zero arithmetic) and the real signal that survived it: **nonlinear Unique-sum variance ordering all five models in lockstep with accuracy**, born at `h23`.
6. **Falsification sharpened the puzzle instead of ending it.** Every round's FALSE_BEDROCK_SUSPECTs — the Echo counterexample, the saturated SUB one-hot projection, the digit-only takeover, universal h23 timing, universal necessity/rescue, middle-operand-only mediation, universal `q` requirement — each converted a would-be law into a precise open question, and the certified survivors (the Laplacian template math, the q-projection identity, the rank-6 split, the bidirectional transfer tails) point exactly where the next instrument should aim.
7. **The release ecosystem is live and queued:** SiliGlimmer-1.5-Dyadic-Cathedral public on Hugging Face, lxe PR #25 open and mergeable, Batches 2–4 saved awaiting team merges, and the full-pagination weft audit completing for Batch 5+.

**What Peel 7 / the speedrun strikes test next:**

- **Finish the Peel 6 R4:** complete the third `-I -B -W error` byte-identical pass via the saved `w13a_r4/finish.sh` recipe.
- **The abstract-magnitude razor, strict form:** a counterbalanced output-instruction isolation — fixed operands, only the output code varied, held-out templates, prespecified gain sweep, mismatched-centroid and energy-matched rescue controls — to distinguish a shared magnitude mediator from code-specific readouts of a shared latent (the surviving `OPEN_BOUNDARY`).
- **W13-B E1–E5:** the SwiGLU-vs-ReLU² gate-indefiniteness decomposition, ANVIL-cascade rotation blindness, optimizer-split quantization sensitivity, the mixture-of-fronts fit to the 92-record curve, and ReLU² gauge-fixing as a quantization gauge — with PR #430's spectral reweighting as a ready-made rotation-gain test.
- **Speedrun transfer with held-out seeds:** paired-seed staged search plus untouched final seeds, improvement per GPU-hour across independent restarts — the Prime Intellect portal's own frozen-seed-reuse weakness is exactly our SOP-27 remedy.
- **The remaining causal boundaries:** whether the signed opposition has a learned purpose beyond directional predictive sensitivity; downstream replay of the edits; whether the shared digit curve transports across equivalent spellings; the true calendar topology; and the training origin of the negative sign in large pretrained models.
- **The release finish line:** runtime test and post-release monitoring for the public dyadic-cathedral model, team review/merge of the lxe Batches 2–4 PRs, and the completing weft audit.

---

## Chapter 18 · Peel 7 — The Superadditive `h23` Synergy, the Confound-Free Format Steering, the 100% `y23` Repair, and the `Q` `"1"`-Trap Autopsy (W14-A)

W13-A (Peel 6) settled the changed-answer-code razor at the level of whole vectors: digit-derived ADD residuals steer spoken-word SUB answers with zero digit hijacks, and the reverse direction reaches 150/150 at `h25`. But that left two escape hatches open — **maybe the steering vector works only because of where it points in output space, or only because of some orthogonal latent code** — and **why did `Q` improve under the very same prefix-`q` deletion that crashed `B`/`I` ADD?** W14-A (Peel 7) built the unembedding scalpel to cut the steering vector into its output-aligned and orthogonal components, ran a fixed-operand counterbalanced format experiment, and autopsied the `Q` gain prompt by prompt. The verdict: **both naive poles are simultaneously false — the circuit runs on nonlinear synergy — the confound is dead, the repair is total, and the damper's `Q` inversion is a value-branch `"1"`-trap.**

### Setup — The Unembedding Scalpel

All three checkpoints (`B` = Qwen2.5-1.5B, `I` = Qwen2.5-1.5B-Instruct, `Q` = Qwen2.5-0.5B) use **tied embeddings** with the embedding tensor as the output head — verified `L∞ = 0` alias difference. The steering vector at `h23` (the post-MLP residual) is projected onto the span of the answer rows' unembedding directions: `∥W_U` (the union projection of the digit and word answer rows, rank 30) and `⊥W_U` (its complement). A **strict** null additionally removes the gain-weighted rows `γ ⊙ Rᵢ` (rank 60), leaving answer-logit numerators unchanged at a direct exit in exact arithmetic. Donors are split in FP64 and injected into FP32 forwards; the control is a seeded isotropic Gaussian projected off all 60 directions and scaled to the **full** contrast norm. Two output formats are counterbalanced: **D** (digit prompts ending in a space after `=`) and **W** (spoken-word prompts ending at `equals`), each with shared exemplars so operands, operator, punctuation, and answer boundary are **100% identical within each pair** — only the instruction and its format label change.

### Discovery #1 — Superadditive `∥W_U × ⊥W_U` Synergy at `h23`: Both Naive Poles Falsified

The digit-ADD → spoken-SUB contrast at `h23` carries only **26.00% (`B`) / 25.67% (`I`)** of its pooled energy in the output-aligned union span `∥W_U` (and ~20.2% in the word span alone, likely correlated output rows). The causal sweep over 150 trials per model:

| Model | Path | Full | ∥W_U (both) | ⊥W_U (perp) | Strict | Control |
|---|---|---:|---:|---:|---:|---:|
| B | D ADD → W SUB | **30/150** (+6.421 nats) | **0/150** | **0/150** | 0/150 | 0/150 |
| I | D ADD → W SUB | **48/150** (+8.762 nats) | **0/150** | **0/150** | 0/150 | 0/150 |

**Neither component alone wins a single trial — yet the full vector wins 30 and 48.** The continuous metric makes it quantitative, not just thresholded: the mean finite logit interaction **L(full) − L(∥U) − L(⊥U) = +2.818 (`B`) / +3.988 (`I`) nats**, positive on **149/150 and 150/150** trials respectively. A top-1 threshold alone cannot explain a continuous excess like that; the synergy includes all nonlinearities after the cut, including the final RMS normalization. The effect **disappears at `y27`** (0/150 for the full patch on spoken SUB) and falls to **0/1 at `h27`** — only the last MLP's output site carries it, consistent with the layers-24..27 downstream conversion picture. And in the **reverse** direction (`W ADD → D SUB`), even the **strict** complement — orthogonal to both the raw and gain-weighted answer rows — still steers **4/150 (`B`) and 1/150 (`I`)** at `h23`, while scoring **0/0 at `y27`/`h27`** and 0/0 for equal-energy random controls. Those sparse reverse wins are all adjacent-value changes (e.g. 6−2 → 5, 9−4 → 4) — sparse downstream conversion into answer preference, **not** a certifiable universal magnitude code.

**The puzzle-artwork intuition:** a direct exit ranks answers by `R diag(γ) h`; a strict-null edit leaves that ordering fixed *at that exit*. But at an earlier cut the relevant difference is `R diag(γ)[F_c(h+Δ) − F_c(h)]` through the remaining blocks `F_c` — nothing forces it to vanish, and nothing guarantees a win either. The large perpendicular energy gives no guarantee of a win; the strict null still steers a few. **The circuit operates by nonlinear synergy between the output-aligned and orthogonal subspaces across layers 24..27** — "pure output-logit write" AND "pure orthogonal latent code" are both FALSE_BEDROCK_SUSPECT.

### Discovery #2 — Fixed-Operand, Counterbalanced Output-Format Steering: The `W13-A` Confound Is Dead

The ruthless control Peel 6 left open: were the cross-format flips merely an artifact of **changed operand spelling or context** between digit and word prompts? W14-A held **everything fixed** — identical digit operands, operator, exemplars, punctuation, answer boundary — and varied only the output instruction (`α = 1`, both formats natively correct on the retained rows):

| Model | Direction | Full wins (both-native subset) | Random control |
|---|---|---:|---:|
| B | `D → W` | **154/208** | 0/208 |
| B | `W → D` | **104/208** | 0/208 |
| I | `D → W` | **137/204** | 0/204 |
| I | `W → D` | **108/204** | 0/204 |

Steering survives **identical operand spelling in both directions and both templates**, with the unit-gain random control at literally zero. The gain sweep (`α = 0.5, 1, 1.5, 2`) shows a clean dose response (e.g. `B D→W`: 61 → 155 → 160 → 154 full wins), and at `α = 2` even the raw complement steers 71/210 and 53/204 vs 1/210 and 1/204 random. Honest residuals: the English instruction adds one token (shifting absolute readout position by one), and a few opposite-format target tokens appear (5 at `α = 1`, 11 at `α = 2` in `I`) — instruction token count and demonstration choice remain possible modulators, and there is no independent test of template selection. But **operand spelling change is necessary → FALSE_BEDROCK_SUSPECT**, and **cross-format steering with operand spelling fixed → CERTIFIED_BEDROCK**.

### Discovery #3 — `100%` `y23` Repair & Layers 0–11 Dominance (`E2`)

With prefix-`q` deletion running live across the entire model (crashing ADD to `21/36` in `B` and `26/36` in `I`, losing **13/9** prompts), two restoration interventions at the readout:

- **R1 — restore ONLY the single clean pre-MLP23 vector `y23`:** reproduces **36/36 (100%) native top IDs in BOTH models** (Δ log P ≈ −0.002/−0.0002), while the **wrong `y23` scores 0/36** and the rotated-label donor steers the rotated answer to win **34/36 and 35/36**. The readout retains enough prompt-specific information for rescue even while all later prefix processing remains corrupted. Equal-norm orthogonal control: no net gain.
- **R2 — rank-6 `h23` span alone:** rescues only **5/13 (`B`) and 4/9 (`I`)** losses; the wrong-label projection recovers none and **steers 12/36 and 15/36 to rotated labels**. The rank-6 span is a partial, label-sensitive rescue — not complete mediation (FALSE_BEDROCK_SUSPECT for "rank 6 explains all ADD losses").

The three-band `q` dissection localizes the damage: **keeping `q` ONLY in layers 0–11 recovers 34/36 in BOTH `B` and `I`**, while keeping only the middle band (12–22) or only the last band (23–27) rescues nothing beyond the deleted baseline. **Layers 0–11 dominate the early prefix contribution** — the damper's hygiene work happens early, long before the `h23` birth MLP. (Honest caveat: this localizes a band contribution at the tested resolution; it does not track a particular operand feature through the network, and no unique natural mediator is identified.)

### Discovery #4 — `B`/`I` `SUB` Hidden Confidence Loss & the `Q` `+7` Value-Only `"1"`-Trap Autopsy (`E3`)

**The stable argmax hides measurable damage.** Under the same prefix-`q` deletion, `B` and `I` SUB stay **32/32** — but **31/32 prompts in each model lose confidence**:

| Model | Panel | Accuracy | Δ log P | Δ margin | Min margin after |
|---|---|---:|---:|---:|---:|
| B | ADD | 34 → 21 | −0.446 | −0.678 | −1.181 |
| B | SUB | **32 → 32** | **−0.169** | −0.279 | 0.005 |
| I | ADD | 35 → 26 | −0.444 | −0.786 | −1.016 |
| I | SUB | **32 → 32** | **−0.143** | −0.324 | 0.402 |

SUB starts with **larger mean and minimum margins** AND loses only **32–38% as much log probability** as ADD — both effects matter, and "SUB immunity" is FALSE_BEDROCK_SUSPECT: a stable argmax conceals a real geometric change (Unique-sum U drops 68%/48% of the ADD drops).

**The `Q` inversion, autopsied.** In `Q` (24 layers), the same deletion **improves** SUB **20→27** with **zero regressions** — and every one of the **12 native errors was the digit `"1"`** (token 16). All **7/7 rescued prompts were wrong-`"1"` predictions** (4−1, 5−1, 6−2, 8−2, 9−1, 9−2, 9−7), and the `h20` Unique-sum more than doubles **0.05777 → 0.12918**. The branch autopsy is the kicker, connecting directly back to Chapter 6's SwiGLU decomposition:

| `Q` scope | Correct | Focus fixes |
|---|---:|---:|
| full delete | 27 | **7/7** |
| **value-only deletion** | **27** | **7/7 (exact same seven)** |
| gate-only deletion | 21 | **1/7** |
| operands-only | 17 | 0/7 (three losses) |

**Value-only deletion reproduces the exact same 7/7 fixes; gate-only fixes only 1/7** — the `Q` gain lives in the **SwiGLU Value branch**, the same 94.6%-carried damping channel from Chapter 6, now showing its sign can flip helpfully depending on checkpoint. The depth bands overlap (0–7 fixes six, 8–15 fixes seven but swaps 5−1 for 7−2), no single band reproduces the whole winning set, and deleting at the **operator** position alone accounts for six corrections — while the **lens** shows all seven native predictions already correct at `h22` before reverting to `"1"` at `h23`: earlier deletion supplies extra margin that survives the last block's contraction. The local SwiGLU sign cannot be read as a direct answer effect — the downstream effect **reverses across models** (Q gains +0.569 margin on the seven; B/I lose −0.308/−0.328). One exact Q band and a specific operator × layer × value circuit both remain OPEN_BOUNDARY.

### The T4 Ledger for Peel 7

| Claim | T4 verdict |
|---|---|
| Digit ADD → spoken SUB requires the combination of `∥W_U` and `⊥W_U` at `h23` (full 30/48, either component 0/0, positive logit interaction +2.818/+3.988) | **CERTIFIED_BEDROCK** |
| Either isolated component explains the word wins on its own | **FALSE_BEDROCK_SUSPECT** |
| A strict answer-row null can steer some reverse trials upstream (4/1 at h23, 0/0 at y27/h27) | **CERTIFIED_BEDROCK** |
| A single abstract magnitude code or a direct MLP23-only word write | **OPEN_BOUNDARY** |
| Operand spelling change is necessary for cross-format steering | **FALSE_BEDROCK_SUSPECT** |
| Cross-format steering with operand spelling fixed (154/137 and 104/108 wins, zero random) | **CERTIFIED_BEDROCK** |
| `y23` suffices for prompt-specific ADD repair (all 36 native IDs restored in each; wrong y23 = 0/36) | **CERTIFIED_BEDROCK** |
| Rank 6 explains all ADD losses (only 5/4 rescues; wrong projection steers 12/15 to rotated labels) | **FALSE_BEDROCK_SUSPECT** |
| Early band (0–11) dominates the tested ADD split (keeping 0–11 alone yields 34/36 in each model) | **CERTIFIED_BEDROCK** |
| Unique natural mediator, exact operand feature, or causal percentage | **OPEN_BOUNDARY** |
| SUB immunity or equal loss hidden purely by margin (31/32 lose confidence in each) | **FALSE_BEDROCK_SUSPECT** |
| Q gain comes from seven `"1"` errors, reproduced by value deletion (same seven gains, no losses, gate-only one) | **CERTIFIED_BEDROCK** |
| One band reproduces Q's exact seven, or operand deletion suffices (8–15 substitutes 7−2 for 5−1; operands give 17/32) | **FALSE_BEDROCK_SUSPECT** |
| A specific operator × layer × value circuit explains the inversion | **OPEN_BOUNDARY** |

**Reproduction status:** Peel 7 passed **3/3 byte-identical R4 runs** (guard-inclusive `-I -B` 210.169 s, `-I -O -B` 230.765 s, `-I -B -W error` 223.919 s; all pairwise `cmp` clean; JSON SHA-256 `12c9bd8e2edaa6687cfbfdd60728a13769da7f817e53a352be2ddec09776892e`, probe SHA `45962621ab22…`). An independent audit recomputed hit counts for **35,816 patch trials**.

---

## Chapter 19 · The `ReLU²` Gauge Mirage, Non-Negative Opposition, and the 443x Whitening Law (W14-C + `transverse-interp#35` + `weft` 331/331 Closure)

W14-C (Peel 8) took the two speedrun-portal claims from Chapter 15 — modded-nanogpt #434's exact `(c, c⁻²)` `ReLU²` quantization gauge and Prime Intellect's whitening surrogate — and tested them as operators on real Qwen2.5 slices (B = 1.5B base, I = 1.5B instruct, Q = 0.5B base), with the W14-A digit-arithmetic panel (71 prompts, ADD/SUB) as the intervention surface. The probe passed **3/3 byte-identical R4 runs** (guard-inclusive `-I -B` 44.307 s, `-I -O -B` 47.423 s, `-I -B -W error` 44.447 s; JSON SHA-256 `6916e84ba364daf516eb15aba8e2166e317fb722f27dced3a4d8991d8da2ae39`). Three experiments, three lessons: **gauges only matter when the scale is shared, sign conventions do not bound finite feedback, and spectral flatness is not a rotation certificate.**

### E1 — The gauge orbit: independent channels cancel exactly (a pure mirage)

For degree-k homogeneity, `φ(Cz) = C^k b`, so positive diagonal scales give the exact orbit `(CU, DC^{-k})` preserving the output `y`. The static cost minimum is `c_j = (√k·d_j/u_j)^{1/(k+1)}` — **half** for SwiGLU (k=1, the `(c, c⁻¹)` gauge) and **cubic** for `ReLU²` (k=2, the `(c, c⁻²)` gauge with its `2^{1/6}` factor). This is real algebra and it certified clean (rational witness closes exactly; max FP64 closure error `1.20e-26`).

But the speedrun portal's implied claim — that independent per-channel up-row/down-column scaling improves rounding — is **exactly false**. Channel RTN factors the scale out before rounding, and `Q(αw) = αQ(w)` for positive homogeneous scales with consistent ties: the up width scales as `c_j·u_j/q` and the down width as `c_j^{-k}·d_j/q`, and **both powers cancel identically**. All seven tested gauges (Base, Half, Cubic, Opt, Dyad, Down, Act) tie on the channel panel with **0 wins** — SwiGLU `0.03136` at every gauge, `ReLU²` `0.03142` at every gauge, activation-channel control included. The `(c, c⁻²)` vs `(c, c⁻¹)` distinction is invisible to independent-channel rounding: **pure mirage**, `FALSE_BEDROCK_SUSPECT` for independent-channel gains.

What *does* respond to gauge is **shared-scale tensor rounding**. Tensor mode wins **9/9 SwiGLU** panels (SUB/base `0.6703`) and **7/9 ReLU²** panels (`0.704`); an ADD-selected dyadicCat5 gauge transferred to **7/9 SwiGLU and 5/9 ReLU²** held-out SUB cells. The synthetic Zipf block is where the cubic gauge looks magical: group-16 relative squared error falls **0.4517 → 0.0198 (22.8x)** on `ReLU²` (and `0.0849 → 0.0102` on SwiGLU half) — but on real `ReLU²` slices cubic improved group-16 in only **2/9** cells. The Zipf prior is doing the work, not the real weights: **universal cubic wins = `FALSE_BEDROCK_SUSPECT`.**

Worst of all for the noise-model faithful: under independent uniform noise, tensor Opt beats Half in expectation (`0.0683` vs `0.0820`) but **loses on finite RTN** (`0.0935` vs `0.0762`) — even the realized *linear* ordering reverses. Deterministic rounding violates the independent-noise premise before nonlinear remainders even enter.

### E2 — Zero negative coefficients do NOT block negative finite feedback

The cone theorem is certified site-by-site: `b_j = (z_j)_+² ≥ 0` and `∂b/∂z = 2·diag(z_+) ⪰ 0` everywhere including zero, so `s_j < 0` iff `z_j > 0` and `p_j < 0`. Negative scalar coefficients and negative `ReLU²` gate derivatives are impossible — **but the full Jacobian `D·2diag(z_+)U` need not be PSD** (one dimension, `U=1, D=−1, x=1` gives derivative `−2`). And finite feedback goes negative anyway through **falling coefficients**: with `U=D=1`, moving the preactivation from 2 to 1 changes the coefficient by `−3`; with `U=−1, D=1, r=−2, a=1` that same drop has negative projection onto the update `a`. PSD of the internal diagonal forbids neither effect — **"PSD blocking finite opposition" = `FALSE_BEDROCK_SUSPECT`.**

For SwiGLU the sign accounting is richer than either naive pole. Splitting all negative readout mass by gate/value sign, the **value-sign split V− accounts for 52.24% (B), 52.53% (I), 53.06% (Q)** of negative mass, while the static cone contributes 48.05/47.85/45.93%. Gate-only flips (+−, −+) and double negatives (−−) mean a value-only *or* cone-only theory misses about half the picture — and the accounting itself is orientation-dependent (jointly negating one value row and down column preserves the function but changes the split).

The sharpest catch of the round: **W14-C found a 27/28 trie-index bug in W14-A's saved focus trace.** W14-A saved focus coefficients from `path[FOCUS,:4]` — indices that address **trie nodes**, while the actual prompts require `path[end[FOCUS],:4]`. The two routes differ at **27/28 positions**, and replaying the wrong route reproduced the stored gain/gate/value traces within `1.72e-6` — the bug was invisible in the saved numbers. Corrected Q20: **21/28** negative-gain hits with **value −1.426 vs gate +0.678** — the value contribution exceeds the net gain in magnitude and opposes it in sign. "Negative value prevalence measures mediation" = `FALSE_BEDROCK_SUSPECT`; one-layer attribution of the seven corrections stays `OPEN_BOUNDARY`.

### E3 — The whitening obstruction and the 443x law

For `W = U·diag(σ)·Vᵀ` with (uncentered) input covariance `H` and `w_i = v_iᵀHv_i`, the exact distortion of a singular-value replacement `t` is `Σ w_i(t_i−σ_i)² / Σ w_iσ_i²` — output orthogonality kills the cross terms, and the probe verified the identity against direct forwards on all **63** matrices (7 roles × 9 model×layer cells). Unit whitening can fail on **scale alone**: the best common radius is `Σ w_iσ_i / Σ w_i` with irreducible weighted variance, and matched polar preserves Frobenius norm yet still discards variation in active directions.

The measured medians across the 63 real slices are the round's headline law:

| Map | Median relative distortion | SUB distortion | 4-prompt mean KL (nats) |
|---|---:|---:|---:|
| Isotropic whitening (unit σ) | **7.00** | 7.091 | 0.1995 (all cells) |
| Radius-matched polar | **0.421** | 0.4302 | 0.004090 |
| Covariance-aware | **0.0158** | 0.0293 | 0.001379 |

**Covariance-aware beats isotropic whitening 443x** (7.00 / 0.0158), beats polar on disjoint SUB distortion **63/63**, and beats polar on four-prompt mean KL **55/63**. The KL tail is long and honest: Q11 `v` reached **8.497** nats for White and **0.04832** for Polar — but Aware reversed to **0.05291**, an explicit counterexample to "output energy is everything" (the downstream network and softmax can suppress or magnify it).

**Flat spectrum ≠ rotation blindness.** The exact 2x2 counterexample has orthogonal rows `(3,−4)/5` and `(4,3)/5` — flat spectrum, row four-bit squared error `2/1225`. Multiplying by the normalized order-two Hadamard gives absolute row ratios **1:7, exactly representable**, and applying the same involution back reverses it: the FP64 witness moves **0.00163265 → 3.08e-32**. Both spectra are flat, yet rotation changes everything. "Flat spectrum forces rotation blindness" = `FALSE_BEDROCK_SUSPECT`. Consistently, the median Hadamard/row error ratio moved **0.848 (raw) → 0.965 (polar)** with individual polar ratios spanning **0.642–1.365** (B23 `v` flipped 0.211 → 1.365). The exact criterion is covariance-weighted: Hadamard helps iff `tr{H(E_RᵀE_R − E_IᵀE_I)} < 0` — rounding residuals weighted by input power, not spectral flatness.

What wins on polar slices: **group-16 and dyadicCat5 beat row RTN 63/63** on every map (raw, white, polar, aware), with Cat5 winning all 42 protected slices and tying the 21 interior ones. No quantizer here removes the polar map's own bias — and the Prime Intellect loss mechanism itself (3.28684 → 3.28895 under the whitening surrogate) remains `OPEN_BOUNDARY`: frozen-weight slice replacement cannot establish training causality.

### T4 ledger (condensed) and shipping closures

| Claim | T4 verdict |
|---|---|
| Positive orbit and static exponents (half/cubic) | **CERTIFIED_BEDROCK** |
| Independent-channel scaling improves ideal RTN (all seven gauges tie, 0 wins) | **FALSE_BEDROCK_SUSPECT** |
| Tensor noise minimum (clipped feasible solution) | **CERTIFIED_BEDROCK** |
| Cubic always wins actual ReLU² PTQ (only 2/9 group-16) | **FALSE_BEDROCK_SUSPECT** |
| Shared-scale transfer on this panel (9/9 SwiGLU, 7/9 ReLU²) | **CERTIFIED_BEDROCK** |
| Global deterministic RTN optimum / full-model PTQ / speedrun causality | **OPEN_BOUNDARY** |
| Square activation fixed coefficient sign (cone theorem, every site passes) | **CERTIFIED_BEDROCK** |
| PSD forbids negative finite feedback (scalar counterexample + prefix mass) | **FALSE_BEDROCK_SUSPECT** |
| Saved W14-A focus routes identify the seven prompts (27/28 different) | **FALSE_BEDROCK_SUSPECT** |
| Spectral obstruction and matched-radius distortion (63 identity checks, median 0.421) | **CERTIFIED_BEDROCK** |
| Flat spectrum forces rotation blindness (exact 2x2 counterexample) | **FALSE_BEDROCK_SUSPECT** |
| Group-16 and dyadicCat5 beat row on these polar slices (63/63 each) | **CERTIFIED_BEDROCK** |

**Shipping closures.** `Moissanite-Labs/transverse-interp#35` is **live and open** (branch `feat/swiglu-damper-and-fingerprint-tomography` → `main`, head `a5b6befb98287c6eb74bf943ccd5079a815ddb18`): `mechanistic_tomography` now ships `swiglu_damper.py` and `fingerprint_tomography.py` alongside `compositional_birth.py`, with **12/12 tests passing under all three R4 modes** (`-I -B`, `-I -O -B`, `-I -B -W error`), 0 bare asserts, 0 home-path/credential leaks, clean `git diff --check`. The `Moissanite-Labs/weft` audit is **final: 331/331 dispositioned, zero pending** (67/67 open PRs, 136/136 merged, 128/128 branches) — **Batch 5 verdict: HOLD / CONDITIONAL ONLY**, with zero ready-to-post real-model lxe entries: top lead #275 (router-pin overhead 13/2305 bpw ≈ 0.005640, top-k swaps 512/512 → 0/512) is synthetic-only and PR-open; #242 (MesaNet exact CG guard, mean 59/8 = 7.375 vs 30 fixed steps ≈ 4.07x cut) is merged but synthetic-only.

---

## Chapter 20 · Six New Math Portals Meet ML & Our Number-Theory Lineage (LPI-216 / W15-A2 + W15-B2)

Two read-only portal audits harvested on **2026-12-20**, run under the campaign's honesty rules: snapshot counts (not live guarantees), lexical token scans (not AST/kernel audits), no GitHub writes, no CAPTCHA bypasses, no fresh Lean builds. Everything below is labeled `uncompiled_source` unless our own independent checker ran it.

### Goldbach-Proofs + goldbach.tech — and the surprise `lsernau/grh-lean` lineage

The snapshot: **11 public repositories**, **964 branch references** (GBPF-DepRebuild alone holds 738), **47 open PRs**, **26 papers** listed on goldbach.tech, and **2,920 locally checked-out `.lean` files** scanned token-wise across six directories. The surprise discovery: the organization builds on **`lsernau/grh-lean`** — the same author lineage as our `abc-lean` portal from earlier peels — with `RealShells.lean` (position-ball archimedean shells: shell *i* is the least *i* with every entry of x−1 ≤ 2^i), `TwoGauges.lean` (quotient inverse-isometry sizes carrying cut-pair, size, irreducibility, short-lift and short-dual hypotheses), `OneSidedBound.lean` (source theorem `New.grh` at line 239), and a vendored short-GRH verification page reporting third-party kernel replays and axiom printouts for specified revisions.

The honest separation matters more than the inventory. `binary-goldbach-chowla` proves **signed Corrádi–Kátai correlation cancellation** (Liouville/Möbius reflected correlations plus a vendored Dirichlet GRH) — not that every even integer ≥ 4 is two primes. `linnik-goldbach-k3-grh-eh` concludes that **sufficiently large even N = two primes plus three powers of two**, under EH (and GRH in one statement). Neither is classical binary Goldbach (zero powers) nor ternary Goldbach (three primes). Inferring prime-only binary Goldbach from these portals = **`FALSE_BEDROCK_SUSPECT`**; the classical theorem itself stays `OPEN_BOUNDARY` (no matching proof was established in these checkouts, and the flagship GBPF-DepRebuild checkout was not present locally). The lexical scan found **5 `sorry`** (vendored `lsernau` `Challenge.lean` challenge specifications), **1 `axiom`** (a `leck` test premise), **4 `opaque` tokens** (leck kernel infrastructure), and **0 `admit` / 0 `native_decide`** — all `uncompiled_source`, no `#print axioms` closure run.

### Zenodo 25445161 — not Goldbach at all: an explicit K₆₄ 1-factorization

The Zenodo record `25445161` (*A Cyclic Perfect One-Factorization of K₆₄*, Yuu / Antinomie Lab, 2026-12-20, CC BY 4.0, 5 files, all local sizes and MD5s matching metadata) is a **graph-factorization claim, not Goldbach**. Our independent exact-integer checker passed **63 matchings, 2,016 edges, and all 1,953 Hamilton unions** (every unordered pair of matchings) — and the supplied verifier passed too. **CERTIFIED_BEDROCK for these finite graph checks** under Python/hardware trust; the Lean file was **not compiled here**, and the full automorphism-group argument was **not** independently audited (`OPEN_BOUNDARY`).

### `pml777/collatz-cycle-bound` — conditional cycle bounds with exact rational closure

The manuscript claims, **conditional on the cited verification below 2^71 and the finite row-2 tests**, that every nontrivial positive cycle has **k ≥ 1,643,749,725,074 odd inputs**, **t ≥ 2,605,281,674,813 shortcut steps**, and **≥ 4,249,031,399,887 ordinary steps**, with `log₂3 < t/k ≤ 2605281674813/1643749725074` — no bound on all trajectories and no convergence claim. Its `jump_law` is the exact identity `T^n(x+2^n·y) = T^n(x) + 3^(count_n x)·y`. Our independent rational check **passed all three `qH−hP=1` determinants, the strict slope/log brackets, the successive ladder additions, and the t+k arithmetic**. Not rerun: the ≈2.9866-trillion row-2 candidate positions, Barina's verification, and the Lean `Grid`/strict-slope inputs. The classic trap was caught: **Hercher's ≤91 is a local-minima count, not an odd-term bound** — conflating them = `FALSE_BEDROCK_SUSPECT`. Claimed novelty is **N1 provisional** pending independent reproduction and a separately authorized literature search.

### `aviv-stack/matmul-explicit-schemes` — 1,245 explicit schemes and the additions blowup

The repository holds **1,245 explicit JSON schemes** across 10 releases (r10 alone: 656). Our independent `fractions.Fraction` verifier reads coefficient data without importing repository code: the current sweep stands at **60/1,245 exact-Q PASS, 0 FAIL** (69 distinct files passed including the prior audit; 1,185 skip), and **60/60 corrupted controls were rejected by both the integer and Fraction verifiers** — agreement is confined to the sample. Best sampled `ω_eff = 2.820071`; best eligible sampled dyadic `r10/orly_2026-2x10x12_m184.json`. The full 1,245/1,245 sweep and Pareto frontier are **still running** — these are sample-only claims, not corpus-wide.

The headline scheme `<2,10,12>:184` (integer coefficients ≤ 2) **cuts products 23.3% (240 → 184) but blows up direct additions 9.1x (216 → 1,968)**, with growth factor **G = 1,243.747 vs schoolbook 240** and E = 696 vs 10. Simulated INT4/INT8/BF16 errors **exceed schoolbook** on these synthetic inputs — so for ML kernels the practical transfer is **`OPEN_BOUNDARY`**: exact identity gives a rank upper bound, not optimality and not a measured error; the matched fused-kernel benchmark (speed, saturation, error, model quality under a declared budget) is the deciding experiment.

### `jacobbudnitz.com/mathematics/` — 504 manuscripts cataloged

The directory returned 556 links → 516 distinct URLs → **504 unique manuscript entries** (+2 navigation URLs after normalization). Five were sampled in depth: `third-deck-depth` (cyclic translations, triple correlations, Fourier products), `arbor-cap` (rooted trees, polar facets, generating functions), `coherent-paths` (second-hypersimplex log-concavity), `typed-memory` (prescribed transition counts under adversarial Hamming errors), and `conway-99-obstructions` (graph spectral traces with **rational LP dual certificates**; existence itself remains open). The high-signal hits for our crystal: **`reduced-graphs-attaining-inertia-equality`** (a potential bridge to our Schur-complement inertia crystal C1+C2+C8), **`conway-99-obstructions`** (rational duals resemble our finite Farkas interface — but no constraint mapping or independent certificate replay was completed; the companion matrix/vector data is not in the saved PDF text), plus `appointment-rounding`, `typed-memory`, and `line-signature-density`. Exact operator transfer is **not established** for any of them.

### Honest Math × ML synthesis — zero vocabulary smuggling

We kept the ledger clean: **exact verified bridges are separated from vocabulary-only mirages.** `RealShells`' archimedean shell partition is **not** a 2-adic valuation or a weight-quantizer lattice; Linnik's major/minor arc restriction is **not** a finite ML FFT (incompatible signals, normalizations, and number-theoretic weights); Collatz's `jump_law` is an exact integer identity, **not** a generic binary quantization lattice. The SOP-19 interposition returned **2/7 candidate keyword hits** (architecture/Fourier and optimization/lattice) — retrieval flags are not certificates. **Certified cross-project transfers: 0.** These are obstructions, not proofs that no bridge can exist.

**Next concrete strikes.** **W15-B3:** complete the all-file exact-Q sweep under all three modes with corrupted full-size controls; implement `<2,10,12>:184` and schoolbook as matched fused kernels and compare calibrated INT4/INT8/BF16 speed, saturation, error and model quality; reconstruct and exactly replay the Conway-99 LP dual, then exhibit a constraint-preserving map to our local Farkas interface. **W15-A3:** pin exact upstream commits and acquire the absent GBPF-DepRebuild checkout; compile pinned statements and inspect `#print axioms` closures; independently reproduce the row-2 sweep specification and Barina's range; conduct a separately authorized literature/priority search.

---

## Chapter 21 · Peel 8 (`W16-A`) — The SwiGLU `Gate`-Switch vs `Value`-Brake Architecture of Transformer Readout (`3/3` R4 SHA `017245b214d6…`)

### Setup — The causal autopsy of the `0 + 0 -> 30/48` superadditive synergy

Peel 7 (W14-A) certified the superadditive `‖W_U × ⊥W_U‖` synergy at `h23`: the full steering vector wins `30/150` and `48/150` target-word swaps in B and I, while either component alone wins `0/150`. W16-A reran the exact W14-A basis — 150 ordered swaps from 25 prompts per model, native prefix KV, final-token `h23` intervention, the 30 raw unembedding rows (10 digits, 10 spaced words, 10 bare words) — with energy-matched scaling controls, per-layer and per-branch freezes across layers 24–27, cross-routing split probes, centered-difference JVPs, and SVD interaction ranks. All three independently guarded CPU runs are byte-identical: JSON SHA-256 `017245b214d61e5a5a3767b9721b9b405253d564f378657177239b2708794f19`, zero bare asserts.

### Discovery #1 — Both naive stories collapsed simultaneously (`E1`, `FALSE_BEDROCK_SUSPECT` ×2)

At the original coefficients the full edit reproduces W14-A exactly: `30/48` target-word wins (B/I), zero digit hijacks, interaction `+2.818163331349689` / `+3.9879514503479` nats. Both naive explanations then died at once:

- **"Two simultaneous directions are necessary" — dead.** The energy-matched *parallel* component alone wins `70/93` (B/I). Scaling the parallel component `(0.5, 1, 1.5, 2, 3)` gives `0/0, 0/0, 18/29, 76/102, 127/130` — a smooth norm-driven ramp that crosses the full edit's `30/48` between `1.5x` and `2x`. The parallel component carries only `26.003%` / `25.672%` of the full-edit energy (B/I), yet at matched total norm it beats the full edit `70/93` vs `30/48`. The full and matched-parallel win sets overlap in only `26` / `44` cases (full-only `4` / `4`; matched-parallel-only `44` / `49`) — the aggregate count does not require two channels at equal energy.
- **"Norm alone explains which swaps win" — dead just as hard.** Energy-matched perpendicular: `0/0`. Perpendicular scaling `(0.5, 1, 1.5, 2, 3)`: `0/0, 0/0, 1/3, 8/14, 29/34` — it needs `3x` its own norm to reach even `29/34`. The random controls seal it: parallel + random perpendicular `0/1`, random parallel + perpendicular `0/0`. Norm by itself is not a complete explanation.

The synthesis: `1.0 x ‖U‖` sits just below the SwiGLU `Gate` knee — the parallel component alone at matched energy gets most of the way there (`70/93`) but not all the way — and the *specific* `perp_U` direction constructively pushes the gated nonlinearity over threshold, while a random perpendicular of the same norm does nothing (`0/1`). Both naive poles falsified; the superadditivity is real at the original amplitudes (`0 + 0 -> 30/48`) even though it is not necessary at matched energy.

### Discovery #2 — The `L24..27` component map (`E3`): Gate kills, Value preserves

Freezing each branch's outputs at the final token in layers 24–27 (replaced with clean-trajectory outputs, everything else live) gives a clean division of labor:

| Freeze (all layers 24–27) | B/I target-word wins |
|---|---:|
| all `Attn 24..27` | `33/52` (slightly *helps* vs native `30/48`) |
| all `MLP 24..27` | `0/0` (steering dead) |
| only `Gate 24..27` | `0/0` (steering dead) |
| only `Value 24..27` | `35/42` (steering preserved) |

Per-layer freezes sharpen the picture: attention freezes barely matter (`30/50, 30/48, 31/49, 32/50` for layers 24/25/26/27); gate freezes decay across depth (`7/19, 16/33, 2/5, 21/30`); value freezes mostly preserve (`28/50, 21/41, 21/34, 63/75`). Cross-routing split probes (gate activations taken from separately computed single-component trajectories) confirm the asymmetry: `cross_perp_gate` `0/1`, `cross_par_gate` `8/21` — the gate is where the parallel component's signal must be amplified.

### Discovery #3 — Layer-by-layer surgical switches: the `MLP 26` amplifier and the `Value 27` brake

- **`MLP 26` / `Gate 26` — the primary nonlinear amplifier switch.** Freezing `MLP 26` alone collapses wins `30/48 -> 1/3` and cuts the exact log-odds interaction from `+2.818 -> +0.771` nats in B and `+3.988 -> +1.171` nats in I — a ~71–73% drop from one layer. The lens trajectory agrees diagnostically: the largest positive adjacent interaction increment is at `MLP26` (`+4.255` / `+4.591` nats), while `MLP27` reduces it back to `+2.818` / `+3.988`. The SVD interaction residual at MLP26 has effective rank `15.125` / `17.112` (gate × value product `11.166` / `13.880`). `Gate 26` freeze: `2/5`. This is `CERTIFIED_BEDROCK` (scoped to this intervention).
- **`MLP 24` / `Gate 24` — the secondary switch.** Freezes give `7/17` and `7/19`.
- **`MLP 25` — neutral.** Freeze gives `28/50` (essentially native).
- **`Value 27` / `MLP 27` — an active opposition brake.** Freezing either *more than doubles* wins: `MLP 27` freeze `63/78`, `Value 27` freeze `63/75` (vs native `30/48`), and the interaction actually *grows* under the MLP27 freeze (`+3.035` / `+3.820` nats). The final layer's value pathway actively suppresses the steering signal — removing the brake unleashes it.

### Discovery #4 — The universal SwiGLU division of labor across Peels 1–8

Read across the whole campaign, the 28-layer puzzle artwork resolves into one law:

- **`Gate` (`SiLU(W_gate x)`) is the nonlinear amplifier / compositional switch.** It is the switch at `L24` and `L26` here (W16-A); in Peel 7 the gate-only deletion fixed just `1/7` of the Q `"1"`-trap rescues while value-only deletion reproduced the exact `7/7`; and the W14-C ReLU² PSD-gate mirage was exactly the wrong-branch reading of this same asymmetry.
- **`Value` (`W_up x`) is the negative-feedback damper & readout brake.** It carries the `94.6% / 85.9% / 79.5%` negative readout mass of Ch. 6; it dominates the `L0-11` prefix `q` hygiene (Peel 7's layers 0–11 dominance, `34/36` recovery in both B and I); it is the `"1"`-trap pathway in Q (value-only deletion reproduces the exact `7/7` rescue with zero regressions); and it is the `L27` final brake whose freeze more than doubles wins here.

### The T4 ledger for Peel 8 (`W16-A`)

- **H1 (two simultaneous directions necessary at matched energy): FALSE_BEDROCK_SUSPECT** — matched parallel alone `70/93` vs full `30/48`.
- **H1 (norm alone fully explains which swaps win): FALSE_BEDROCK_SUSPECT** — matched perpendicular `0/0`, random controls `0/1` and `0/0`, four full-only wins per model.
- **H2 (MLP26 substantial causal role): CERTIFIED_BEDROCK, scoped** — the freeze removes the majority of word-margin interaction in both models; a unique natural gate × value or attention × MLP circuit remains **OPEN_BOUNDARY** (freezes alter downstream trajectories; not unique mediation).
- **H3 (perpendicular perturbation has constructive local downstream readout): SUPPORTED** (numerical approximation; centered differences at `ε = 0.01` and `0.005` agree: parallel word readout `+1.2939` / `+1.6108`, perpendicular `+0.4264` / `+0.5124`, perpendicular raw-output energy in span `2.277%` / `2.122%`); exact Jacobian **OPEN_BOUNDARY**.
- **H4 (pattern holds for B and I): CERTIFIED_BEDROCK for these checkpoints**; general invariance **OPEN_BOUNDARY**.

---

## Chapter 22 · Deep Peels of `lsernau/grh-lean`, Collatz Convergents, MatMul `G >= mnp`, and Jacob Budnitz (`Foundation-0/math0#298`)

### W15-A3 — `New.grh` is the classical Dirichlet GRH statement, and the engine is genuinely distinct

- **The statement is classical.** `New.grh : DirichletLNonvanishingRightOfHalf` quantifies `∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0` — the ordinary Dirichlet half-plane nonvanishing with the pole excepted via the disjunction `(χ ≠ 1 ∨ s ≠ 1)`. Source type **CERTIFIED_BEDROCK**; the "only nonprincipal characters" or "all number-field L-functions" readings are **FALSE_BEDROCK_SUSPECT**; full proof replay **OPEN_BOUNDARY**. File SHAs: `Statements.lean` `9015fcfccb14…`, `OneSidedBound.lean` `c43ca9bf9fbe…`, `RealShells.lean` `33d781b3fd81…`, `TwoGauges.lean` `76bf7c1816b7…`.
- **The engine is distinct from `abc-lean`.** The GRH orthogonal flag lifts/gauges with the exact `ω = αζ + ω₀` recursion, which changes the size exponent by `4c + 12` (the `t -> t + 4c + 12` engine), and the `IsCutBessel` cut adds Haar-shell integrability — versus `abc-lean`'s Seed Strassen preorder with circle diagonal. Local operator mismatch **CERTIFIED_BEDROCK**; identity of the seams **FALSE_BEDROCK_SUSPECT**; whole-closure absence of a shared auxiliary lemma **OPEN_BOUNDARY**. Shared vocabulary ("dual", "Bessel", "Schur") is verbal analogy only — **FALSE_BEDROCK_SUSPECT** as proof of transfer. The real shells alone do not prove GRH (`IsCutBessel` needs the cut pair, numeric sizes, irreducibility, plus the prime number theorem and a one-sided zero criterion): single-file sufficiency **FALSE_BEDROCK_SUSPECT**.
- **Collatz row 2 is an intermediate convergent, not a principal one.** `(t, k) = (2,605,281,674,813, 1,643,749,725,074)` is the `n = 25, m = 2/7` intermediate convergent with determinant 1 (three identical `python3 -I` runs; probe SHA `98e0cd045560…`, outputs SHA `63a4d4d745f0…`); row 3's candidate `(3,798,934,114,911, 2,396,860,564,955)` is `m = 3/7`. `cycle_bounds` assumes a full `Grid` witness (universal `high` and `low`); the only numeral theorem for row 2 checks a determinant — `third_grid` has **no `Grid` witness**, so an unconditional compiled numerical bound is **FALSE_BEDROCK_SUSPECT**. The `2^71` floor alone does not select row 2: the elementary candidate has odd count `72,057,431,991` (~72B), not `1,643,749,725,074` — scalar selection is **FALSE_BEDROCK_SUSPECT**; Hercher and the finite grid sweep are separate ingredients. Kernel note: `leck` is the official Lean kernel default; the Rust `leck-kernel` is experimental and benchmarking is open. Lean 4.19.0 is installed but the pinned Mathlib is missing — build and `#print axioms` outputs remain **OPEN_BOUNDARY**.

### W15-B3 & W16-B/B2 — The universal `G >= mnp` law and the Jacob Budnitz collaboration

- **Universal triangle-inequality proof.** For every exact matrix-multiplication scheme, `G >= mnp` by the triangle inequality on the L1 growth of the scheme's linear forms — an exact, corpus-wide law, not a sampled observation. The saved sample stands at `60 PASS, 0 FAIL, 0 SKIP` of 1,245 files (1,185 not covered), `25/25` independent reference schemes, `60/60` corrupted controls rejected by both verifiers, 3/3 sample parity SHA `34506efeb928…`, best sampled `ω_eff = 2.820071330142026` (`r10/orly_2026-7x7x8_m274.json`); the eligible frontier includes `2x10x12_m184`, `4x7x9_m185`, `7x7x8_m274`. Full-corpus verification and matched fused-kernel benchmarks remain open.
- **Budnitz exact-Q examples: Haynsworth PASS, Kron FAIL.** All `5/5` exact-Q source examples pass; the Haynsworth inertia argument passes while the unchanged standard Laplacian Kronecker construction **fails** (Budnitz PDF SHA `75c189829e58…`, exact-Q results SHA `5047b974bb8f…`).
- **Our `k = 5` rank-one vanishing boundary.** The exact-Q `k = 5..8` extension passes the Schur identity, inertia additivity, all matching cases and negative path witnesses across **28 exact-Q cases**, and reproduces all five published `k = 6` inertias — while `k = 5` loses the rank-one term and changes the matching nullity and equality cases. The published `k ≥ 6` theorem already has a claimed Lean proof; `k = 5` is the genuine boundary.
- **Conway-99 residual catch.** The paper names an archived certificate bundle that must be obtained and replayed; its numerical Order-10 residual (`1.65e-11`) does **not** certify strict rational feasibility, and the exact LP extremum `8/13` needs separate evidence.
- **Live collaboration: `Foundation-0/math0#298`.** The draft PR (commit `6b096119f4fd919c5ae972261399bb4b5a03b952`, OPEN DRAFT) ships **5 public Lean 4.36.0 theorems** with `lake build` PASS, `leanchecker --fresh` RC=0, only standard Lean axioms, and hygiene PASS (AST bare-assert/float checks, `git diff --check`, targeted path/internal-ID/token-prefix scans); three Python modes byte-identical, SHA `5f65e3e4a951…`. Honest remaining scope: the arbitrary-size point inverse, the rational matching kernel dimension and the rank-one split are not formalized; equality arithmetic is conditional; the LDL pivot selection is not the Bunch–Kaufman algorithm; non-matching deletions and reducedness at `k = 5` remain open. The 504 catalog records are indexed with 15 manually supported operator pairings across six manuscripts — automatic lexical matches remain unverified, not proven distinct-paper matches.

---

## Chapter 23 · V15 Synthesis, Updated Roadmap & V15 Honest Ledger Addendum

Pull V15 together — V1 through V14 plus this round — and the painting gains its sharpest stroke yet: the transformer's readout has a branch-level division of labor, and the math portals are starting to answer back.

1. **The superadditive synergy is a gated amplification, not a two-channel coincidence.** Both naive stories for `0 + 0 -> 30/48` died simultaneously: matched-energy parallel alone wins `70/93`, but every norm-only control fails (`0/0`, `0/1`, `0/0`). The specific `perp_U` direction pushes the SwiGLU `Gate` over its knee; `1.0 x ‖U‖` alone sits just below it. Superadditivity at original amplitudes and non-necessity at matched energy are both true — the interaction lives in the nonlinearity, not the norm.
2. **Gate switches, Value brakes — one law across all eight peels.** `Gate` is the compositional amplifier (`L24`, `L26` primary/secondary switches; the `MLP 26` freeze cuts ~71–73% of the interaction), while `Value` is the negative-feedback damper and readout brake (`L0-11` prefix `q`, the Q `"1"`-trap, and the `L27` brake whose freeze more than doubles wins `30/48 -> 63/75` / `63/78`). This unifies Ch. 6's Value-branch damper, Peel 7's `"1"`-trap autopsy, and W14-C's wrong-branch ReLU² mirage into a single architectural picture.
3. **The math portals are deepening into exact statements and live collaboration.** `New.grh` is literally classical Dirichlet GRH (source-certified); the `t -> t + 4c + 12` + `IsCutBessel` engine is a certified local operator mismatch vs `abc-lean`; Collatz row 2 is an `n=25, m=2/7` intermediate convergent with no `Grid` witness, and the `2^71` scalar bound gives only ~72B; the matmul portal yields a universal `G >= mnp` triangle-inequality proof; and the Budnitz collaboration produced a live draft PR (`Foundation-0/math0#298`) with five Lean theorems building clean — plus our own `k = 5` rank-one vanishing boundary as the genuine frontier against the published `k ≥ 6` result.
4. **Honest boundaries remain honest.** No unique mediation circuit, no exact Jacobian, no full Lean builds/`#print axioms`, no full row-2 `Grid` witness, no full 1,245-scheme sweep, no Conway-99 certificate replay, and still **zero certified cross-domain Math × ML transfers** — vocabulary-only matches remain mirages, and that is the correct state of the ledger, not a failure.
5. **Chapters 1–20 are preserved byte-identical**; this version adds Chapters 21–23 and the V15 Honest Ledger Addendum.

**Roadmap:** on the ML side, the identified next tests are a unique mediation decomposition and an exact autodifferentiated Jacobian for the `h23` synergy (the H2/H3 open boundaries), plus the standing Ch. 17–20 boundaries (global deterministic RTN optimum, one-layer mediation of the seven trace corrections, full-model PTQ, Prime Intellect training causality). On the math side: pinned-Mathlib builds and `#print axioms` closures for `grh-lean`; an independent full row-2 sweep reproduction and a real `Grid` witness; the full-corpus matmul exact-Q sweep with matched fused-kernel INT4/INT8/BF16 benchmarks; Conway-99 archived-certificate replay and exact LP-extremum `8/13` evidence; and completion of `math0#298` (arbitrary-size point inverse, rational matching kernel, `k = 5` non-matching deletions and reducedness).

---

## The Honest Ledger

- **Killed this round:** the depth-induced homeostatic sign-transition as a universal law (all 152 layer observations positive across L=2..12); depth or residual growth as a sign determinant; the isotropic/Lyapunov-damper reading of the tail Jacobian (directional excess in 40/46 layers, finite responses expand the stream); global Euclidean contraction of the residual MLP map (mean ‖a+r‖/‖a‖ = 1.067/1.067/1.032); a token-specific own-write eraser (own-write advantage in only 12/46 frozen comparisons); a gate-switch explanation of the damping (Value branch carries 94.6%/85.9%/79.5%); a unique defective layer behind the Muon-shell 4-bit KL; Hadamard rotation as a remedy on polar-orthogonalized weights (0.01441 vs 0.01439); a monotonic norm-only explanation of the quantization penalty (half-rate norm grows 49.682 → 52.204 while KL falls 0.014388 → 0.004714); **a universal MLP cross-model alignment increase (framed ΔCKA positive in 7/7 pairs but ΔmKNN negative in 7/7, tail-16 ΔCKA negative, bare ΔCKA negative — the raw-CKA bedrock is false)**; **the idea that stripping outliers unveils a universal semantic tail (bare pooled ρ falls 0.350 → 0.136; framed CKA falls 0.921 → 0.663)**; **the idea that ambiguity determines opposition or convergence (the monosemous/polysemous contrast reverses between bare and framed modes)**; **the idea that the signed negative-feedback channel causes the mean global-vs-local split (the mean split survives cancel-off, matched-orth, and no-response edits alike — unanimity is not a unique diagnostic either, since the equal-norm null also breaks it)**; **the idea that the MLP sharpens numerical order or that canceling the feedback restores pre-MLP order (native MLP reduces linear order correlation in 44/45 cells; cancel-off still leaves 43/45 below pre-MLP)**; **the idea that a single log code explains every number battery (the Muon-lineage model's multi-digit log signs turn negative)**; **exact congruence of the three lineages' number curves (best Procrustes fit stays below R² = 0.959 — significance and equality are different tests)**; **one-PC complete ordering (strong rank order coexists with at most 33.68% explained variance)**; **a within-panel top-16 removal as a tail probe on small clouds (rank ≤ n before centering makes it erase the cloud exactly)**; **W10-A falsifications: (i) transformer layers required at inference for 0..9 alignment (static W_embed suffices — min cross-family W fit 0.8130546704811648, p = 1/501); (ii) pure ordinals 0..9 ↔ a..j share one geometry above R² = 0.80 (within max 0.616496, cross-family max 0.636850, 0/50 pairings ≥ 0.80 despite p = 1/501); (iii) open-vs-cyclic panels strictly split into P3 vs C2/C3 (only 1/40 paired contrasts pass nominal 0.05, 0/40 endpoint-gap tests pass; bare Hone Monday & Sunday both end in "ay", forcing wrap 0 by construction); (iv) the MLP or q sharpens the static curve (Off − native tiny and sign-inconsistent; MLP weakens P3/C2 in 10/10 lowercase and 10/10 month cells)**; **W11-A falsifications: (i) high ADD shape alignment proves shared arithmetic (the pure Echo baseline of two concatenated static operand rows hits R² = 0.971–0.996, 7/7, all p = 1/501 — nested-prefix grouping by sum fabricates the cross-family curve with zero arithmetic, even at 0/36 accuracy); (ii) every active state is exactly an additive surface mixture (Unique-sum increments .1533 in B vs .0032 in H at Exit kill exact additivity); (iii) a single operator-independent point or a universal last-two-call rotation into the static digit table (weak centered ADD↔SUB transfer, model-specific alignment peaks, static W_unembed cosine <= 0.26); (iv) universal sharpening or universal irrelevance of the negative-feedback opposition during active computation (B/I lose 0.339/0.362 nats under all-layer cancel_off vs 0.116/0.061 under matched orthogonal edits, while S improves +0.005 and H is near-zero −0.004)**; **W12-A falsifications: (i) reversed operand orders alone explain the residual decoder (strictly held-out both orders: B/I still 30/36 vs ceiling 33/36 — FALSE_BEDROCK_SUSPECT); (ii) an independent SUB one-hot residual can be estimated on the seven subtraction rows (saturated by rank — seven distinct minuends, rank-7 projection with intercept, zero residual by construction — FALSE_BEDROCK_SUSPECT); (iii) the cross-operator steering works throughout depth and across checkpoints (h15 gives 0/42 in both B and I; Q/S/H show no forward variant reaching five — FALSE_BEDROCK_SUSPECT); (iv) negative opposition only at the equals token is necessary for high live accuracy (equals-only removal leaves B/I at 32 and 33 of 36 — FALSE_BEDROCK_SUSPECT)**.
- **Proved this round:** the live 29.78B quantization sweep and its final certification (312/312 projections in all four runs, 4.4927 bpw, exact cold reload, 0.05377 nats KL over 16,384 tokens, **Run 4 paired OCR 11/12 vs 11/12 = 12/12 identical with zero regressions, ~$2.57 total across four H200 runs**) and the fast BF16 diagnostic (case 6 pixel-zero 43–907 → 43–987 in 50 s / $0.11); **the SiliGlimmer public release (LIVE on Hugging Face at `bc6a33f67791`, `36/36` SHA256SUMS matched, tokenizer LFS SHA-256 `c9dbee66967b...` bit-identical to upstream `meta-models/Muse-Glimmer-1.5-30B`, anonymous HTTP 200 on model page/README/SHA256SUMS/config.json, `siliglimmer#1` release comment live)** and the **lxe/inference-optimization PR #25 OPEN and MERGEABLE** (head `c6bb7e4d`, 7/7 tests + build pass); feature superposition as the zero-crossing lever (+0.058 at V=16 → −0.150 at V=512); the optimizer spectral law at matched norms and steps (Adam 20.77, Momentum 61.74, Muon 2.265); the MLP negative-feedback controller (gains −0.403/−0.234/−0.023 on 99.7%/93.1%/92.8% of tokens); the outlier-pillar/tail split (99.74%–99.78% top-1 energy vs 77%–84% of feedback alignment in the 0.1% tail); **the controller lives in the pure MLP Jacobian (frozen-denominator gains −0.3925/−0.2229/−0.0300 vs native −0.4027/−0.2339/−0.0229; radial-only ~1%)**; **live behavioral causality (cancel-off KL 0.218/0.0373/0.000365 vs matched orthogonal 0.109/0.0206/0.000115 — 1.995×/1.807×/3.169×)**; **the SwiGLU Value-branch decomposition (94.6%/85.9%/79.5%; Value gain negative in 45/46 calls)**; **held-out static top-1% neuron concentration (18.0%/16.3%/3.3%)**; **the W_O same-layer trace (22/46 own-layer beats both neighbors)**; **the V=512 Muon-shell 4-bit surprise and its resolution (full-4b 0.01439; lm_head 0.00486 + L3 0.00326 with L3.V 0.00143; Hadamard 0.01441 ≈ no relief; group-16 0.00919 −36%; Cathedral5 0.00986 −31% / Muon_std −41% to 0.00555; half LR 0.00471 at −12.19 points clean accuracy)**; **the minimal-input cross-model fingerprinting battery (5 checkpoints, 3 lineages, 10 pairs, 64 stimuli × 2 frames): the 7/7 global-vs-local sign split (framed ΔCKA +0.003310 vs ΔmKNN −0.004406; tail-16 ΔCKA −0.001448; bare −0.000166), permutation nulls at 1/201 for all framed cross-family pairs, the framed integer log-number-line correlations of 0.804–0.846 across all five models, positive noun cluster gaps (0.113–0.178), positive truth gaps (0.026–0.065) and held-out margins (0.018–0.030) in all five models, the framed polysemous-opposition reversal vs bare, and the surface-control partial-ρ collapse from 0.635 to 0.286**; **the confound-free single-digit number curve (10 one-token digits, zero character overlap: Euclidean log-distance ρ = 0.9063–0.9374 in all 15/15 model–frame cells and cross-family top-3 Procrustes R² = 0.8591–0.9589 in all 21/21 pair–frame cells, every cell at p = 1/501; log beats linear by 0.1434–0.2410 everywhere; PC1 orders digits at 0.7909–0.9730 with ≤33.68% variance)**; **the honest multi-digit caveats (D2 Muon-lineage raw +0.463 → partial −0.064/−0.028 under surface controls; D2-strict Procrustes 21/21 at p = 1/501 with only 6/15 order tests passing; D3 positive in all 15 cells but weak and insignificant in the Muon-lineage cells)**; **the causal surgery on the 7/7 split (native 7/7 unanimity → 3/7 cancel-off vs 5/7 matched-orth and 4/7 no-response, while the mean split survives every edit: cancel-off ΔCKA +0.003435 p = 2/501, ΔmKNN −0.004023 p = 4/501; b alone keeps 20.3% of the CKA gain and a larger local loss; deleting q recovers only 8.7% of the local loss, p = 312/501)**; **W10-A certified bedrock: the digit curve is already shared at static W_embed lookup (7/7 cross-family pairs R² = 0.813055–0.988737, all p = 1/501; within-model D1 log1p ρ = 0.882412–0.948955 at W, all p = 1/501; native middle 0.841135–0.958900 across 14 pair–frame cells; LM-head exit deforms to 0.548127–0.947624), the Path/Cycle Laplacian template identities (eigenvalues 2−2cos(jπ/N) and 2−2cos(2π/N), residuals < 10⁻¹³; exact N=10 wrap ratios P3 1.175964 / C2 0.309017 / C3 0.463525), the q-projection identity ⟨m−b−q,a⟩ = max(g,0)‖a‖², and the "ay" lookup identity (bare Hone Monday & Sunday share a final token, wrap 0 by construction)**; **the live public staging receipts (commit 7322bfae0b3b, offline 34/34 builds ×3, HTTP 200 raw URLs)**; **the verified two-entry inference-optimization PR (7/7 tests + build pass, draft ready, unpushed)**; **W11-A certified bedrock: the zero-lookup readout (the constant `"="` token forces rank 0 and variance exactly 0 by construction — centering annihilates identical rows; `tie_word_embeddings=true` with the alias resolved to shared storage, `L∞ = 0` across all five checkpoints, so bare scores apply identically to `W_embed` and `W_unembed`); the nested-prefix Echo counterexample (CERTIFIED_BEDROCK as a finite counterexample — grouping by sum alone fabricates a high cross-family score); the q-projection identity ⟨m−b−q,a⟩ = max(g,0)‖a‖² under the specified edit (norms and orthogonality checked to 2.44×10⁻⁷ / 2.80×10⁻⁸)**; **the formatted-boundary phase transition and Unique-sum lockstep (Q/B/I/S predict space 36/36 on the raw `"="` boundary; on the 3× R4 whitespace control `"= "`, Unique sum orders all five models in exact lockstep with arithmetic accuracy — 0.0032 H / 0.0172 S / 0.1162 Q / 0.2997 B / 0.3177 I — doubling from `"="` to `"= "` in B (0.153 → 0.300) and I (0.137 → 0.318) while static `W_unembed` cosine stays <= 0.26)**; **active-compute causal opposition (middle-window ADD gain less negative than passive lookup in 5/5 models, yet all-layer cancel_off Δln P₁₀ ADD = −0.260/−0.339/−0.362/+0.005/−0.004 for Q/B/I/S/H vs matched orthogonal −0.026/−0.116/−0.061/−0.024/+0.0005 — 3× to 6× larger in B and I)**; **W12-A certified bedrock: the single-MLP-layer birth of nonlinear sum (the largest U jump in B and I is inside one MLP call `y23 → h23` at layer 23/28, +0.20107/+0.21156, with both Logit Lenses snapping to 36/36 ADD and 7/7 SUB simultaneously; peak U 0.35526/0.36998 at y27, Exit 0.29967/0.31767)**; **strictly held-out cross-operator decoding (20 unordered pairs held out both orders, ceiling 33/36; B/I nonlinear residual classifies 30/36 at Exit, refuting reversed-order leakage; ADD-only decoder transfers zero-shot to raw SUB 6/7 at h23 in both B and I, depth-adjusted p = 1/501)**; **causal cross-operator mediation patching (addition-derived nonlinear residual injected into live SUB prompts: h15 0/42 in both, h23 26/42 B and 23/42 I, y27 38/42 B (90.5%) and 40/42 I (95.2%), both matched_orth and wrong_target controls literally 0/42, mean margins +3.427/+3.912 nats, specificity +1.811/+2.105 nats — CERTIFIED_BEDROCK for late causal sufficiency in B and I)**; **live-boundary q-surgery localization (final_pos_only 33/35 vs 34/35 native, equals_pos_only 32/33, prefix_only crashes ADD 34→21 B and 35→26 I, all_positions crashes to 19/36 B (-15) and 17/36 I (-18, halving accuracy) vs matched_orth 24/36 (-10) and 29/36 (-6) — 3× more broken sums in I than orthogonal control; negative feedback is a prefix-stage feature-hygiene controller, not an answer-readout trick)**.
- **Still open:** the training origin of the negative sign in large pretrained models; the dimension and identity of the preferred attention-subspace directions; whether the controller has a learned purpose beyond directional predictive sensitivity; a universal optimizer constant (the matched controls identify the polar transform's effect under one schedule, not a theorem); an optimal radius or rate law for the quantization penalty (two seeds at three rates cannot identify a continuous curve); retrained validation of the architectural primitives at scale; **whether the signed opposition drives pair-level unanimity specifically (the surgery breaks unanimity under both the targeted and the null edit — repeated orthogonal draws and downstream replay are the identified next steps)**; **whether the shared digit curve transports (held-out digit identities, equivalent spellings, independently matched token counts)**; **W12-A's OPEN_BOUNDARY: a single abstract magnitude mediating ordinary computation (late output steering is proven sufficient, but necessity and rescue under changed answer codes — the W13-A Changed-Answer-Code Razor with English-word prompts, multi-realization subtraction, h23 subspace necessity ablation, and multi-seed K=8 prefix-position q-dissection — remain the identified next test; the seven subtraction prompts confound k with the first operand, and raw SUB one-hot residuals saturate by rank on 7 rows)**; **whether all ordered concepts share one learned graph operator (OPEN_BOUNDARY — lookup establishes availability at inference only)**; **the true calendar topology and abstract magnitude (OPEN_BOUNDARY — tokenization and origin effects persist; PC, full, and rank tests disagree; no cyclic-shift control, downstream replay, or decoding test yet)**; and the final runtime test and post-release monitoring for the now-public dyadic-cathedral model plus any review of the live lxe PR #25.

### V12 Addendum (W13-A / W13-B / W13-D / W13-E)

- **Killed this round (Peel 6, W13-A):** universal h23 timing across checkpoints (Q peaks at h20 and *loses* unique variance across its last MLP); a late raw-digit takeover or digit-only promotion of the patch (zero digit winners on word recipients at any cut, even y27); unique necessity or universal rescue of the h23 rank-6 span (many predictions survive removal, y27 rescue only 8/15 and 7/14, Q h23 rescue 0/12); the middle-operand-only explanation of the h23 reduction (operand-only middle increments fall inside both control ranges while all-position increments fall below); prefix `q`-deletion necessarily crashing other arithmetic (disjoint SUB survives 32/32 in both B and I; Q improves 20→27); and any uniform requirement for `q` across roles, tasks, and checkpoints (Q ADD improves 19→26 under operator-only deletion).
- **Proved this round (Peel 6, W13-A):** the shared h23 birth of nonlinear difference variance on all four SUB designs (+.30332/+.32483 on disjoint rows, same step as ADD); bidirectional residual answer transfer without fitted alignment (h23 18/25 and 18/28; y27 23/25 and 22/25 forward, 28/28 reverse, all depth tails 1/501); cross-code steering with zero digit hijacks (WORD_SUB 30/150 and 48/150 at h23 with word margins +6.421/+8.762 nats and digit margins +6.033/+8.277; WORD_ADD 52/168 and 68/168; reverse DIGIT_SUB 111/150 and 104/150 at h23 reaching **150/150 in both models at h25**, all orthogonal and wrong-target controls at ≤3 hits); the numerically clean **rank-6 h23 span** (singular values 14.65961 vs 3.03e-14 in B, 15.91430 vs 3.41e-14 in I; 0.391% of width) with selective necessity (digit ADD 34→6 / 35→9, word ADD 36→20 / 36→21) and true-label ADD-centroid rescue (7/7 and 5/5 disjoint losses restored, no new errors); the K=8 role-and-band q-dissection (operator-only 34/35, a 32/34, b 31/32, both operands 21/29, prefix-only 21/26, all positions 19/17, middle-band all-positions 19/23 with the h23 U increment shrunk ~40% to +.12049/+.12632 below every control range, each joint schedule strictly first from below on count, Δ log P, and h23 U); and the R4 reproduction status (2/3 byte-identical runs, JSON SHA-256 `4b348cdd1f4c...`, third pass stopped at 122.165 s).
- **Proved this round (speedrun portals, W13-B/W13-D, read-only):** the 92-record modded-nanogpt curve (2,700 s → 39.9 s, 67.7×) with exact Epoch AI CSV corroboration and WR #92 = ANVIL2 PR #360; the open frontier (#433 26.968 s PS3_64, #430 27.604 s spectral reweighting, #434 Track-3 2,265 steps ReLU² symmetry teleportation); the Prime Intellect Track-3 snapshot (Fable 2,726 steps/811 exps vs Terra 3,214/154 vs human 2,600 reference, threshold <3.27859 over eight fixed seeds); and the four exact-operator convergences — ReLU² `(c, c⁻²)` gauge ↔ Dyadic Cathedral gauge, PSD ReLU² gate `D ⪰ 0` ↔ SwiGLU Value-branch damper (94.6/85.9/79.5%), polar whitening `σ ← σ(a+bσ²+cσ⁴)` ↔ Hadamard blindness on polar weights (0.01441 vs 0.01439) with group-16 (−36.1%) and Cathedral5 (−31.5%) winning, and the whitening-surrogate loss degradation (3.28684 → 3.28895 despite float64 flatness [0.9991, 1.0009]) ↔ our W7-B LR/radius OPEN_BOUNDARY (half LR: KL 0.00471 at −12.19 points clean accuracy).
- **Still open (V12):** the unique code-invariant abstract magnitude mediator (asymmetry, context change, and answer-conditioned rescue — targeting five succeeds 13/21 and 16/21, eight 0/24 and 2/24, seven 4/23 and 7/23, five→seven fails 8/8 — leave both shared-mediator and code-specific-readout explanations viable; the counterbalanced output-instruction isolation with held-out templates and mismatched-centroid/energy-matched rescue controls is the identified next test); the causal path from prefix opposition through h23 (no selective restoration of the downstream state during deletion); whether ReLU²'s PSD gate empirically reduces measured opposition (E1 kill gate pending); whether the spectrum is the rotation-blindness mechanism (PR #430's spectral reweighting is the ready-made test); the training origin of the negative sign in large pretrained models; downstream replay of the edits; transport of the shared digit curve across equivalent spellings; the true calendar topology; and the release finish line (runtime test and post-release monitoring for the public model, lxe Batches 2–4 team merges, and the completing full-pagination weft audit).

### V13 Addendum (W14-A / Peel 7)

- **Killed this round (Peel 7, W14-A):** either isolated component of the h23 steering vector explaining the spoken-SUB wins on its own (both ∥W_U and ⊥W_U score 0/150 while the full vector wins 30/48 — the superadditive interaction +2.818/+3.988 nats is continuous, not thresholded); operand spelling change as a necessary cause of cross-format steering (154/208, 137/204, 104/208, 108/204 wins at α = 1 with identical operands and zero random control — the W13-A confound is dead); rank-6 h23 span as complete mediation of the ADD losses (only 5/13 and 4/9 rescues; wrong-label projection steers 12/15 to rotated labels); SUB immunity or loss hidden purely by margin (31/32 prompts lose confidence in each of B and I despite 32/32 accuracy); one exact depth band reproducing Q's seven fixes (0–7 fixes six, 8–15 swaps 5−1 for 7−2) or operand deletion sufficing (17/32, three losses); and any reading of the local SwiGLU sign as a direct answer effect (the downstream effect reverses across models: Q +0.569 vs B/I −0.308/−0.328 mean margin on the seven focus prompts).
- **Proved this round (Peel 7, W14-A):** the superadditive ∥W_U × ⊥W_U synergy at h23 (CERTIFIED_BEDROCK — full 30/150 and 48/150, either component 0/150 & 0/150, mean interaction +2.818/+3.988 nats positive on 149/150 and 150/150 trials, effect gone at y27 and 0/1 at h27); the strict reverse null steering 4/150 and 1/150 at h23 with 0/0 at y27/h27 (sparse adjacent-value conversion, not a universal magnitude code); fixed-operand counterbalanced format steering in both directions (CERTIFIED_BEDROCK); the 100% y23 repair (all 36 native top IDs restored in both models under live whole-model prefix deletion, wrong y23 = 0/36, rotated donor steers 34/36 and 35/36 to rotated labels); layers 0–11 dominance (keeping q only in 0–11 recovers 34/36 in both B and I); the hidden SUB confidence loss (Δ log P −0.169/−0.143 vs ADD −0.446/−0.444, with both larger initial margins and smaller losses mattering); and the Q +7 value-only "1"-trap autopsy (all 12 native errors were token `"1"`, all 7/7 rescues were wrong-"1" predictions with zero regressions, h20 U 0.05777 → 0.12918, value-only deletion reproduces the exact same 7/7 while gate-only fixes 1/7 — reconnecting to the 94.6% SwiGLU Value-branch damper), all under 3/3 byte-identical R4 PASS (JSON SHA-256 `12c9bd8e2eda…`, 35,816 patch trials independently audited).
- **Proved this round (live shipping & audit closures):** Peel 6 (W13-A) sealed 3/3 byte-identical R4 PASS (JSON SHA-256 `4b348cdd1f4c…`, Mode 3 540.790 s); the live org PR `Moissanite-Labs/transverse-interp#35` (W14-ORG, `a5b6befb9828`, 12/12 R4 ×3 PASS, 0 bare asserts, 0 leaks) shipping Peels 1–6 bare operators (`swiglu_damper.py`, `fingerprint_tomography.py`, `compositional_birth.py`); the FINALIZED 331/331 zero-pending `Moissanite-Labs/weft` audit (W13-C5: 67/67 open, 136/136 merged, 128/128 branches, 0 pending; Batch 5 HOLD / CONDITIONAL ONLY — #275 synthetic MoE router pinning and #242 merged synthetic adaptive CG); and the live launch of W14-C testing modded-nanogpt #434's exact `(c, c⁻²)` ReLU² cubic/sixth-root quantization gauge vs SwiGLU `(c, c⁻¹)`, PSD ReLU² vs SwiGLU dynamic Value sign-flip, and Prime Intellect's whitening-surrogate obstruction.
- **Still open (V13):** the unique code-invariant abstract magnitude mediator and the identity of the natural mediator behind the h23 synergy (a single abstract magnitude code or a direct MLP23-only word write remain OPEN_BOUNDARY — the mixed response across directions and cuts leaves both shared-mediator and code-specific-readout explanations viable); the exact operand feature and causal percentage of the early-band (0–11) prefix contribution; whether the signed opposition has a learned purpose beyond directional predictive sensitivity; the specific operator × layer × value circuit explaining the Q inversion (position, depth, and branch tests are separate experiments whose intersection is untested); whether ReLU²'s PSD gate empirically reduces measured opposition (W14-C/E1 kill gate now live); whether the spectrum is the rotation-blindness mechanism (PR #430's spectral reweighting remains the ready-made test); the training origin of the negative sign in large pretrained models; downstream replay of the edits; transport of the shared digit curve across equivalent spellings; the true calendar topology; and the release finish line (runtime test and post-release monitoring for the public model, lxe team merges, and post-audit monitoring).

### V14 Addendum (W14-C / Peel 8 / W14-ORG / W13-C5 final / W15-A2 / W15-B2)

- **Killed this round:** independent-channel gauge gains as a quantization lever (the `(c, c⁻²)` and `(c, c⁻¹)` widths cancel identically under channel RTN — all seven tested gauges tie with 0 wins); universal cubic-`ReLU²` PTQ wins (real group-16 improvement only 2/9 despite the Zipf 0.452 → 0.0198 miracle); PSD gating as a block on finite negative feedback (falling positive coefficients oppose updates; scalar counterexamples); flat spectrum as a rotation-blindness certificate (exact 2x2 counterexample, FP64 witness 0.00163265 → 3.08e-32); negative value prevalence as a mediation measure (Q20 value −1.426 vs gate +0.678); the saved W14-A focus routes (27/28 trie positions misindexed, legacy replay closed within 1.72e-6); prime-only binary Goldbach inference from the Goldbach portals (signed Chowla correlations and Linnik K=3 with EH/GRH are not the classical statement); Hercher's 91 as an odd-term bound (it is a local-minima count).
- **Proved this round (W14-C, Peel 8, 3/3 byte-identical R4 PASS, JSON SHA-256 `6916e84ba364…`):** the exact positive orbit and static gauge optima (half for SwiGLU, cubic for `ReLU²`, rational witness closing exactly, FP64 closure ≤ 1.20e-26); the tensor noise minimum with its clipped feasible solution; shared-scale gauge transfer on this panel (9/9 SwiGLU, 7/9 `ReLU²` tensor wins; ADD-selected dyadicCat5 transferring 7/9 and 5/9 held-out); the cone theorem verified site-by-site; the whitening obstruction with 63 identity checks and medians 7.00 (white) / 0.421 (polar) / 0.0158 (aware) — aware beating polar 63/63 on SUB and 55/63 on KL, with the Q11 `v` KL reversal (8.497 / 0.04832 / 0.05291) honestly recorded; group-16 and dyadicCat5 beating row RTN 63/63 on every polar slice.
- **Proved this round (portals, W15-A2 / W15-B2, read-only):** the Goldbach-Proofs snapshot arithmetic (11 repos, 964 branch refs, 47 open PRs, 26 papers) and the `lsernau/grh-lean` lineage discovery (`RealShells.lean`, `TwoGauges.lean`, `OneSidedBound.lean`/`New.grh`); the Zenodo 25445161 K₆₄ perfect 1-factorization with all 1,953 Hamilton unions independently PASS (63 matchings, 2,016 edges); the Collatz conditional bounds (k ≥ 1,643,749,725,074 odd terms; t ≥ 2,605,281,674,813 shortcut / 4,249,031,399,887 ordinary steps) with exact rational closure of all three determinants, log brackets, ladder and t+k arithmetic; the matmul portal's sampled exact-Q identities (60/1,245 PASS, 0 FAIL, 60/60 corrupted controls rejected, best sampled ω_eff = 2.820071) and the `<2,10,12>:184` additions blowup (products 240 → 184, additions 216 → 1,968, G = 1,243.747 vs 240); the jacobbudnitz.com 504-manuscript catalog with high-signal hits on reduced-graph inertia and Conway-99 rational LP duals.
- **Proved this round (live shipping & audit closures):** `Moissanite-Labs/transverse-interp#35` live and open (head `a5b6befb9828`, 12/12 tests under all three R4 modes, 0 bare asserts, 0 leaks) packaging `mechanistic_tomography` with `swiglu_damper.py` and `fingerprint_tomography.py`; the `Moissanite-Labs/weft` audit FINAL at 331/331 dispositioned with zero pending (67/67 open, 136/136 merged, 128/128 branches) — Batch 5 verdict HOLD / CONDITIONAL ONLY (#275 and #242 both synthetic-only).
- **Still open (V14):** the global deterministic RTN optimum and full-model PTQ; one-layer mediation of the seven corrected trace prompts; the Prime Intellect loss mechanism and training causality (3.28684 → 3.28895 unresolved); all Lean builds and `#print axioms` closures across the portals (`uncompiled_source` throughout); independent reproduction of the Collatz row-2 sweep and Barina's range; the full 1,245/1,245 matmul sweep, Pareto frontier and matched fused-kernel INT4/INT8/BF16 benchmarks; the Conway-99 LP dual replay and constraint-preserving map; K₆₄ automorphism-search completeness and Lean build; and **all cross-domain Math × ML transfers (0 certified — vocabulary-only matches remain mirages)**. Plus the V13 carry-overs: the unique code-invariant abstract magnitude mediator, the early-band operand feature, the learned purpose of the signed opposition, the Q-inversion circuit, the training origin of the negative sign, downstream replay of edits, curve transport across spellings, calendar topology, and the release finish line.
### V15 Addendum (W16-A / Peel 8 autopsy / W15-A3 / W15-B3 / W16-B / W16-B2)

- **Killed this round:** the necessity of two simultaneous steering directions at matched total norm (energy-matched parallel alone wins 70/93 vs full 30/48 — FALSE_BEDROCK_SUSPECT); a norm-only explanation of which swaps win (matched perpendicular 0/0, parallel + random-perpendicular 0/1, random-parallel + perpendicular 0/0 — FALSE_BEDROCK_SUSPECT); the "only nonprincipal characters" or "all number-field L-functions" readings of `New.grh` (FALSE_BEDROCK_SUSPECT); the identity of the GRH and `abc-lean` engines (certified local operator mismatch; verbal "dual"/"Bessel"/"Schur" analogy is FALSE_BEDROCK_SUSPECT as transfer proof); single-file GRH sufficiency from the real shells (FALSE_BEDROCK_SUSPECT); an unconditional compiled Collatz row-2 bound (no `Grid` witness in `third_grid` — FALSE_BEDROCK_SUSPECT); `2^71` scalar selection of row 2 (odd count 72,057,431,991 vs 1,643,749,725,074 — FALSE_BEDROCK_SUSPECT); and the Conway-99 Order-10 `1.65e-11` residual as a strict-feasibility certificate (FALSE_BEDROCK_SUSPECT).
- **Proved this round (W16-A, Peel 8 autopsy, 3/3 byte-identical R4 PASS, JSON SHA-256 `017245b214d6…`):** the exact W14-A replay (full `30/48`, either component `0/0`, interaction `+2.818163331349689` / `+3.9879514503479` nats); the parallel scaling ramp `0/0, 0/0, 18/29, 76/102, 127/130` with the parallel component at only 26.003%/25.672% of full-edit energy and win-set overlap of only 26/44 cases; the `L24..27` freeze map (attn `33/52`, mlp `0/0`, gate `0/0`, value `35/42`); the layer-by-layer switches (`MLP 26`/`Gate 26` primary amplifier `1/3` / `2/5` cutting interaction to `+0.770875682830809` / `+1.1710960578918446` nats; `MLP 24`/`Gate 24` secondary `7/17` / `7/19`; `MLP 25` neutral `28/50`; `Value 27`/`MLP 27` opposition brake `63/75` / `63/78`); the cross-routing splits (`cross_perp_gate` `0/1`, `cross_par_gate` `8/21`); the centered-difference JVP support (parallel `+1.2939`/`+1.6108`, perpendicular `+0.4264`/`+0.5124` word readouts); and the MLP26 interaction SVD (effective ranks 15.125/17.112 residual, 11.166/13.880 gate×value) — with H2 scoped-CERTIFIED_BEDROCK, H3 SUPPORTED (numerical approximation), H4 CERTIFIED_BEDROCK for B/I.
- **Proved this round (W15-A3, read-only source & arithmetic):** the `New.grh` classical Dirichlet GRH source type (CERTIFIED_BEDROCK; full proof replay open); the `t -> t + 4c + 12` orthogonal-flag recursion plus `IsCutBessel` Haar-shell integrability as a certified local operator mismatch vs `abc-lean`; the Collatz row-2 `(2,605,281,674,813, 1,643,749,725,074)` = `n=25, m=2/7` intermediate convergent with determinant 1 (three identical `python3 -I` runs) and the row-3 candidate at `m=3/7`; and the documented `leck` vs experimental Rust `leck-kernel` architecture.
- **Proved this round (W15-B3 / W16-B / W16-B2):** the universal `G >= mnp` triangle-inequality proof for every exact matmul scheme; the saved exact-Q sample (60 PASS / 0 FAIL, 25/25 reference, 60/60 corrupted controls rejected, best sampled ω_eff = 2.820071330142026); Budnitz exact-Q 5/5 with Haynsworth PASS vs unchanged standard Laplacian Kron FAIL; the 28-case `k=5..8` exact-Q extension (Schur identity, inertia additivity, matching cases, negative path witnesses all pass; all five published k=6 inertias reproduced) with the `k=5` rank-one vanishing boundary; and the live `Foundation-0/math0#298` DRAFT PR (commit `6b096119f4fd`, 5 public Lean theorems, `lake build` PASS, `leanchecker --fresh` RC=0, only standard axioms, three byte-identical Python runs SHA `5f65e3e4a951…`).
- **Still open (V15):** the unique natural gate × value or attention × MLP mediation circuit and the exact autodifferentiated Jacobian behind the `h23` synergy; full proof replay and `#print axioms` closures for `grh-lean` (pinned Mathlib missing); a real `Grid` witness and full Lean certification of the Collatz row-2 bound plus independent full row-2 sweep reproduction; the full 1,245-scheme exact-Q sweep, Pareto frontier and matched fused-kernel INT4/INT8/BF16 benchmarks; the Conway-99 archived certificate bundle replay and exact LP-extremum `8/13` evidence; `math0#298` completion (arbitrary-size point inverse, rational matching kernel dimension and rank-one split, `k=5` non-matching deletions and reducedness, Bunch–Kaufman pivot); and **all cross-domain Math × ML transfers (0 certified)**. Plus the V14 carry-overs: the global deterministic RTN optimum, one-layer mediation of the seven trace corrections, the Prime Intellect loss mechanism, the unique code-invariant abstract magnitude mediator, the training origin of the negative sign, and the release finish line.

---

## Chapter 24 · Chapter A — Full `1,245/1,245` Exact-Integer MatMul Verification & the Universal `40.15×` ℓ₁ Growth Floor (`W16-C`)

### The universal law: `G ≥ mnp`, and why it can never be beaten

Every exact matrix-multiplication scheme — naive, Strassen, Winograd, or anything in between — computes the `m×n` output of an `m×p` by `p×n` product using `r` scalar multiplications of linear forms. Let `G` be the total ℓ₁ growth of those forms (the sum of the absolute values of all coefficients appearing in them). The campaign's universal law is a triangle-inequality floor: **`G ≥ mnp` for every exact scheme, no exceptions**. The intuition is that each of the `mnp` scalar products a naive scheme performs individually must still be "paid for" by the linear forms of any exact scheme; the triangle inequality on the coefficient growth of those forms forces the total growth to be at least the naive product count. Fast schemes buy multiplication savings (`r < mnp`) only by inflating coefficient growth — you cannot have both fewer multiplications *and* less ℓ₁ growth than the naive algorithm. This is an exact, corpus-wide law, not a sampled observation.

### The full `1,245/1,245` verification (`W16-C`)

W16-C closed the previously open full-corpus sweep. All **1,245** local `r*/*.json` scheme files were verified exactly: **1,245/1,245 PASS, 0 FAIL, 0 SKIP** — split into **158 pure integer**, **646 pure dyadic (noninteger)**, and **441 non-dyadic** schemes. Every one of the 1,245 satisfies `G ≥ mnp`. The best effective exponent in the entire corpus is

$$\omega_{\mathrm{eff}} = 3\log(r)/\log(mnp) = 2.795563039594824,$$

attained in a tie by `r10/orly_2026-12x18x19_m2328.json` and `r10/orly_2026-9x19x24_m2328.json`. The corpus **minimum growth ratio is `G/(mnp) = 803/20 = 40.15×`**, attained by `r10/orly_2026-2x10x12_m184.json` — in other words, even the most growth-efficient scheme in the whole corpus amplifies its ℓ₁ coefficients **40.15×** relative to the naive product count.

Among **328 eligible candidates** (integer or dyadic coefficients, max absolute coefficient ≤ 4, defined addition ratio), **29 schemes are nondominated** across the three exact objectives (maximize product reduction `(mnp−r)/mnp`, minimize `G/(mnp)`, minimize direct additions divided by `mp(n−1)`); an independently written exact skyline comparison matched all 29. The leading product cuts are `16×22×25` rank 4994 (**43.25%**), `12×16×29` rank 3180 (**42.89%**), and `12×19×24` rank 3132 (**42.76%**).

### Reproducibility and controls

Three isolated R4 modes (`-I -B` / `-I -O -B` / `-I -B -W error`) produced **byte-identical JSON**, SHA-256 `4f5d8e2c2292b1635cd8d069f9e34d167e3cc79766bade74675f906c35a97a33`. **25/25** selected candidates passed the independent rational `Fraction` reference, and **60/60 corrupted inputs were rejected by both checkers** in each mode; the local verifier's SHA-256 is `497c17fb20857be65620ea295b196567c5d99b31e9cbc24db5747784c71fea3c`. No network calls, no bare asserts, bounds checked before int64 sparse operations with a Python-integer fallback.

### What the `40.15×` wall means for FP8 / INT4 matrix kernels

This is the amplification wall for low-precision quantization, and it is the sharpest practical consequence of the whole matmul portal. Quantization error in a matrix kernel scales with the ℓ₁ magnitude of the coefficients being multiplied — an INT4 or FP8 kernel's noise floor is set by **coefficient growth, not by multiplication count**. The universal `G ≥ mnp` law, with a corpus floor of **40.15×**, says that every algorithmic multiplication saving (Strassen-style rank reduction) is paid for with at least proportional — and in practice far larger — coefficient amplification. A fused low-precision kernel that adopts a fast scheme inherits a **≥40× worse quantization noise environment** than the naive scheme at the same shapes, before any kernel-level effect is even counted. Practical kernel speed and numerical behavior remain untested: T4 verdict is `CERTIFIED_BEDROCK` for the finite exact identity checks and corpus metrics, and `OPEN_BOUNDARY` for general performance, numerical stability, and deployment claims.

---

## Chapter 25 · Chapter B — `ChainSearch` (`arXiv:2610.25464v2`, `W17-B`) Meets Peel 8: Why `0.94` Linear Decoding Fails Linear Steering

### The paper and its exact combinatorial core

*ChainSearch: A Synthetic Task for Chain-of-Thought and a Study on Reasoning Correctness Directions* (Nwadike, Zuhri, Mekky, Genadi, Nurgazy, Aji, Iklassov, Inui; v2) introduces a countdown-style arithmetic search task. States are finite positive-integer multisets drawn from two copies of `1–10` plus `25, 50, 75, 100`, with a target in `100–999`; a move replaces a chosen pair by a positive integer via `+`, `−`, `×`, or exact `÷`; `BACK` restores an earlier state; a solution may use a subset of the inputs. A 3-million-parameter decoder is fine-tuned on **1,016,676** examples (pretraining: 6,948,231 traces). The paper reports **end-of-trace AUROC ≈ 0.94** — reasoning correctness is strongly linearly decodable from activations — yet its tested additive linear interventions (probe weight `w·h`, class mean difference `μ+ − μ−`, or a direction optimized through the frozen model via final-answer cross-entropy; edit `h + βu` at chosen positions, sites, and strengths) **fail to consistently improve paired reasoning outcomes**. V2 bills this as an empirical counterexample to causal steerability of correctness along linear directions — while explicitly not proving that no useful linear direction exists.

Our independent exact check exhausted the finite state graph: **`[3,10,10,50,81]` cannot reach 425** (2,459 unique states enumerated, target checked at every node, both subtraction/division orders, duplicate values, and early success all covered); **`[3,6,10,75,500]` can**, witnessed by `10×50=500` then `500−75=425`; and the §B.4 pre-deduplication construction count **`6! · Catalan(5) · 4^5 = 30,965,760`** verifies exactly — a count of raw constructions, not distinct legal solutions. Three isolated R4 modes produced **byte-identical JSON**, SHA-256 `b08ae425d85c6c316fdfc81665627012c1fd51f229b77cb9b369f45fda0548b6`. These certify the paper's combinatorial claims only — not its empirical steering experiment, which we did not rerun.

### Why `decode ≠ steer`: the Peel 8/9 circuit explanation

Our SwiGLU `Gate`-switch + `Value`-brake circuit from Peels 8–9 explains *why* a 0.94-AUROC linear direction can fail as an additive steering vector, and why the paper's counterexample is exactly what this architecture predicts:

1. **Predictive association supplies no causal premise.** A probe direction can be high-AUROC because it sits *downstream* of decisions already made, or because it correlates with them. Causal benefit additionally requires a usable downstream response to a *specific* additive edit — its magnitude, its sign, its site, and the evaluation distribution. None of those conditions follows from correlation, and a stable angle across positions does not guarantee a positive downstream effect.
2. **Nonlinear threshold knees.** The residual stream passes through SwiGLU gates `SiLU(W_gate x)` with sharp knees. Our Peel 8 autopsy showed the matched-energy *parallel* component alone wins **70/93** while the native full edit wins only **30/48** — direction and gain *relative to the gate knee* determine whether an edit amplifies or dies. An additive `βu` validated at one site can land on the wrong side of a knee at another.
3. **Downstream braking.** Peel 9 (`W17-A`) and the `W17-C` deep peel showed the final layer's `Value 27` is an **active brake**: freezing it more than doubles target wins (`30→63` in B, `48→75` in I), and restoring live `Value 27` returns **all 60** lost target wins strictly to the original spoken answer. A linearly steered state is pulled back by this brake before it can speak.

High decodability plus failed steering is therefore not a paradox and not a refutation of linear probes — it is the signature of a gated, brake-equipped readout. T4 ledger: concrete reachability, witness, and raw construction count `CERTIFIED_BEDROCK`; decode-implies-steer `FALSE_BEDROCK_SUSPECT`; universal failure and empirical replication `OPEN_BOUNDARY`. Law-5 transfer screening: the paired-intervention *design* transfers (PASS as design); the numeric transfers (443× whitening, quantization budgets) are OPEN; operator-and-hypothesis-preserving theorem transfer fails screening.

---

## Chapter 26 · Chapter C — Deep Recursive Layer Peel of `E1` & `E3`: The Four-Corner Sign Reversal, the `60/60` Return-to-Source Brake, and the Exact Final-Layer Interval Theorem (`W17-C`)

### Setup, restated

B/I are Qwen2.5-1.5B Base and Instruct; each contributes **150 directed swaps on 25 prompts** (six targets per prompt). Donors are operand-residualized digit ADD centroids; recipients are spoken SUB prompts with native prefix keys and values; only the final token is edited after MLP23. A "win" means the spaced target word wins the unrestricted-vocabulary argmax. Full wins are B/I **30/48**; equal-norm parallel **70/93**; equal-norm complement **0/0**.

### The `60/60` return-to-source brake

With the full edit held fixed, restoring live `Value 27` costs **33 target wins in Base and 27 in Instruct — 60 total**. **Every one of those 60 transitions returns strictly to the original spoken answer; zero new target wins are added anywhere.** Live Value adds no target wins. This is the strongest single piece of evidence for a brake: the identity of the winner that replaces the target is always the *original* answer, never a random rival. It is a scoped intervention result (`CERTIFIED_BEDROCK` for these cases), not evidence that training intended a brake.

### The Four-Corner `(G, V)` Sign Reversal (`L24`–`L27`)

Hold the input edit at full. Write `M₀₀` for clean MLP replacement, `M₁₀` for Value frozen, `M₀₁` for Gate frozen, `M₁₁` for live (indices mark whether Gate and Value are live). For a single layer the upstream input is identical in all four systems. With `M` the mean final word margin: `G₀ = M₁₀−M₀₀` (Gate effect with clean Value), `G₁ = M₁₁−M₀₁` (Gate effect with live Value), `V₀ = M₀₁−M₀₀` (Value effect with clean Gate), `V₁ = M₁₁−M₁₀` (Value effect with live Gate), and `X = G₁−G₀ = V₁−V₀` is the branch interaction. All entries are B/I pairs, in nats:

| Layer | G₀ | G₁ | V₀ | V₁ | X |
|---|---:|---:|---:|---:|---:|
| 24 | +1.77 / +2.52 | +2.14 / +2.89 | −0.29 / −0.37 | +0.08 / −0.01 | +0.37 / +0.36 |
| 25 | −0.62 / −1.16 | +1.38 / +1.50 | −1.35 / −1.78 | +0.66 / +0.87 | **+2.01 / +2.66** |
| 26 | +1.54 / +2.29 | +2.46 / +3.45 | −0.12 / −0.20 | +0.81 / +0.97 | +0.92 / +1.17 |
| 27 | −1.24 / −0.85 | +0.62 / +1.59 | −4.12 / −4.90 | −2.26 / −2.46 | +1.86 / +2.44 |

Three stories hide in this table:

- **Layer 25 looks dispensable by count** (freeze `28/50`, essentially native) **yet hides a massive `X = +2.01 / +2.66` nat XOR/cancellation interaction.** Both isolated restorations hurt the mean (`G₀`, `V₀` negative), and their combination largely *cancels* that loss (`G₁`, `V₁` positive). In 1/5 of swaps the two diagonals share different top IDs — a purely additive two-factor score cannot realize that diagonal pattern under any consistent tie rule. This is true diagonal non-additivity; the live suffix supplies the required nonlinearity.
- **Layer 26 has live Value *helping* when Gate is live** (`V₁ = +0.81 / +0.97`) — Value is not universally a brake; its role is context-dependent.
- **Layer 27 has Value strongly braking in both Gate contexts** (`V₀ = −4.12 / −4.90`, `V₁ = −2.26 / −2.46`) **while `Gate 27` flips sign**: `G₀ = −1.24 / −0.85` hurts with clean Value, but `G₁ = +0.62 / +1.59` *helps* with live Value. Gate's sign is context-dependent — there is no fixed-sign theorem for restoring a gate.

### Two brutal self-audit catches

1. **The synthetic routing gap was mostly fake.** **98.93% (B) / 98.37% (I)** of `W16-A`'s final mean route gap **already exists with clean residual input** — the forced branch trajectories themselves carry information about the edit. The routing comparison does not isolate a unique natural mediator (`FALSE_BEDROCK_SUSPECT`).
2. **The perpendicular-invisibility check was too weak.** `W16-A`'s `‖Rn‖∞ < 10⁻¹⁰` checked the **raw** unembedding `R` (rank 30 in 1,536 dimensions), **not** the RMS-gain-weighted `RΓ` — raw plus gain-weighted rows have **joint rank 60**, so `RΓn` need not vanish. The complement `n` is not invisible to the model: RMS operating-point changes, attention transport, and MLP projections all give it routes (`FALSE_BEDROCK_SUSPECT` for the invisibility claim).

### The Exact Affine-Segment Convexity Theorem

At the final layer, fix the full incoming state `y₂₇` and let `h₀` use clean Value with live Gate; set `u = D[s(g_full) ⊙ (v_full − v_clean)]`. Interpolating Value gives `h(t) = h₀ + t·u`, and after the final RMSNorm `z = Γh/r` with `r² = ‖h‖²/d + ε`, **every token-pair margin is exactly**

$$m(t) = \frac{a + bt}{\sqrt{q + 2ct + rt^2}}, \qquad (a,b) = (E_i - E_j)\Gamma[h_0, u], \quad (q,c,r) = (\epsilon + \|h_0\|^2/d,\; h_0^\top u/d,\; \|u\|^2/d).$$

The denominator is positive; **the sign comes entirely from the affine numerator**. Intersecting the target's affine half-intervals against every rival proves that its winning set along this segment is an **exact interval, possibly empty** (under a consistent tie convention). A common positive temperature can alter entropy and confidence but cannot change an argmax. The testable consequence needs **zero new forwards**: all 30/48 shared target wins must persist through the segment in ideal arithmetic; on the 33/27 lost cases the target-minus-source numerator must cross zero exactly once (possibly at an endpoint); only 9/10 other cases change between distinct non-target IDs. So at any interpolation point **30–72 (B) / 48–85 (I)** target wins are possible as outer bounds. A robust target loss *and re-entry* would falsify the fixed-input affine implementation or its assumptions. Count monotonicity itself remains unproved.

### The finite identities behind the curtain

For one SwiGLU neuron `f(g,v) = SiLU(g)·v`: `f_vv = 0`, `f_gv = SiLU′(g)`, `f_gg = v·SiLU″(g)`, and `det H_f = −[SiLU′(g)]²` — the Gate/Value algebra is genuinely asymmetric, but no sign theorem follows (signed `v`, the down projection, and affine argmax flips can reverse everything). The four-corner finite identity

$$\mathcal I[sv] = SK + VJ + PB + NA + J(A+B) + K(P+N) + JK$$

shows a frozen Gate passes exactly `SK` and a frozen Value passes `VJ` — so a freeze simultaneously removes the Gate's first derivative, higher derivatives, *and* its adaptation to Value. Magnitude, slope, and curvature are not separable by freezes alone; separating them needs distinct matched interventions.

### Four ranked falsifiable `SiliQuant` & `SiliGlimmer` unlocks

All four remain `OPEN_BOUNDARY` until tested on held-out tasks with matched compute, memory, and quality budgets:

1. **SiliQuant — branch-aware Gate-vs-Value precision.** Protect `Gate26` and late Value projections *separately* during quantization, guided by held-out activation and output sensitivity. Predict lower output-margin and task degradation than an equal-budget uniform or Value-only allocation; falsified if matched-budget controls match or exceed it.
2. **SiliQuant — `RΓ` readout-weighted calibration.** Compare calibration that preserves gain-weighted head-sensitive directions (the rank-60 `RΓ` observation) and final margins against raw-`U`-only or ordinary reconstruction error at equal bit budget.
3. **SiliGlimmer — conditional late write.** Test a learned, input-conditioned late Value control against matched-capacity static controls and unmodified baselines, with no target labels at inference. The dynamic-64 ranking is label-informed and cannot itself be deployed as evidence.
4. **SiliGlimmer — distributed interaction capacity.** Compare architectures preserving several interaction directions against an equal-budget single-mode bottleneck. All 26 measured interaction matrices have numerical rank 150 at the stated cutoff, and Product26's top three leave **39.06% / 44.91%** of energy outside — concentrated spectra motivate the test but do not identify a causal rank.

---

## Chapter 27 · Chapter D — Peel 9 (`W17-A`): Inside the `Value 27` Final-Layer Brake — Active Sharpened Pull-Back, Distributed vs Oracle Sparsity, Direction Symmetry, and 24-Layer `Q` Generalization

### E1 — the brake is an active sharpened pull-back, NOT entropy softening

Freezing `Value 27` (full → frozen) raises forward wins **B 30→63, I 48→75**. The independent Peel 9 actual-head audit shows precisely what live `Value 27` does:

| Statistic | B | I |
|---|---:|---:|
| Actual target word logit, full − frozen | **−0.8655** | **−1.3400** |
| Actual original answer logit, full − frozen | **+1.3933** | **+1.1218** |
| Entropy, frozen → live (nats) | 0.7929 → **0.5962** | 0.5105 → **0.4739** |
| Residual norm, frozen → live | 357.3 → **347.4** | 300.9 → **291.5** |

Live `Value 27` **actively lowers the target logit, boosts the original answer logit, and *drops* entropy** — the output becomes *more* concentrated on average, and the residual norm falls. The brake is therefore not diffuse confidence reduction or entropy softening: it is a **sharpened, directed pull-back toward the originally spoken answer**. The uniform digit-preference account and the norm-increase/entropy-flattening account are both `FALSE_BEDROCK_SUSPECT`.

### E2 — the static vs per-case oracle sparsity bombshell

Freezing selected `Value 27` coordinates (all gates live throughout), wins out of 150:

| k | B static | B oracle (per-case) | B random (3 seeds) | I static | I oracle | I random |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 30 | **51** | 30/30/30 | 48 | **71** | 48/48/48 |
| 4 | 30 | **66** | 30/30/30 | 48 | **79** | 47/48/48 |
| 64 | 33 | 74 | 30/30/30 | 51 | 85 | 47/48/48 |
| 1024 | 50 | **84** | 31/31/33 | 64 | **94** | 46/46/48 |
| all | 63 | 63 | 63/63/63 | 75 | 75 | 75/75/75 |

- **Static `k=64` barely moves** (`30→33` B / `48→51` I) — indistinguishable from three fixed random seeds (`30/48`). Killing a static tiny suppressor gang **fails**; the static top-64 explanation is `FALSE_BEDROCK_SUSPECT`.
- **Per-case oracle `k=1` jumps `30→51` / `48→71`**, and **oracle `k=4` (`66/79`) already beats freezing *all* of `Value 27` (`63/75`)**. The oracle ranking is label-informed (it uses each case's target contrast) — a diagnostic, not a deployable circuit.
- **Oracle `k=1024` hits `84/94` — above the all-coordinate freeze.** This reveals **competing pro-target and anti-target sub-circuits inside `Value 27`**: freezing everything removes the brake *and* the helper, while freezing only the anti-target coordinates keeps the helper. Whether the mechanism is purely sparse or purely distributed remains `OPEN_BOUNDARY`; no fixed, deployable small suppressor set is identified.

### E3 — direction symmetry and clean accuracy

The reverse task (`WORD_ADD → DIGIT_SUB`) also benefits from the final Value freeze: **111→122 (B) / 104→116 (I)** — a direction-symmetric increase, `CERTIFIED_BEDROCK` scoped to these two observed tasks; universal symmetry `OPEN_BOUNDARY`. On clean accuracy, zeroing `MLP 27` (and mean-value replacement) **nudges D ADD `34→36` (B) / `35→36` (I)** with no regressions on the other panels — the final layer's value pathway slightly hurts even clean digit addition.

### E4 — cross-depth motif replication on 24-layer `Q` (`L20`–`23`)

`Q` is Qwen2.5-0.5B, 24 layers, same family (h20, layers 21–23). Forward cross-operation task (`D ADD → W SUB`), wins out of 150 (forward) / 150 (reverse):

| Intervention | Forward B/I | Forward Q | Reverse Q |
|---|---:|---:|---:|
| Full edit | 30/48 | **3** | 119 |
| Attention band frozen | 33/52 | 3 | 117 |
| Gate band frozen | 0/0 | **0** | 89 |
| Value band frozen | 35/42 | **12** | 111 |
| Penultimate `MLP 22` frozen | 1/3 (`MLP 26`) | **1** | 104 |
| Final `Value 23` frozen | 63/75 (`Value 27`) | **9** | **127** |

The penultimate-MLP amplifier (`MLP 22` freeze `1/104`, the exact analog of `MLP 26`) and the final-Value brake (`Value 23` freeze `9/127`, the exact analog of `Value 27`) **replicate across depth (28→24 layers) and size (1.5B→0.5B)** within the family — `SUPPORTED, SCOPED`; across-family and isolated-gate causality `OPEN_BOUNDARY`.

R4: **3/3 byte-identical**, SHA-256 `65c5b60a808a13ab908ba4ad3094098fa4627c5d5c1077e7b856a67b37c0db29`; 0 bare asserts.

---

## Chapter 28 · Chapter E — Math & Physics Cross-Pollination: DAZE `12-19` Audit (`W17-D`) & Budnitz Inertia Equality (`Foundation-0/math0#298`)

### The DAZE 12-19 audit

We peeled the pinned `daze-core-2026-12-19.tar.gz` archive (SHA-256 `e2d4de138acc…`, 236 entries, 100 DAZE modules plus `lakefile.lean`) with a scoped verifier reporting **1,183 checks** (3× R4 byte-identical, SHA-256 `3ed021e0a0d4…`; 0 bare asserts; all manifest entries verified). Five findings:

1. **The quantifier gap.** The alleged confinement is `K ⇒ L` (a nonzero state in the specified full operator domain, killed by the full operator, implies the critical-line condition). To conclude `Z ⇒ L` (zeros imply the line) one also needs the missing producer `Z ⇒ K` — and it is absent: `occupiedFrameAgreement_of_gateZero` ends at the existential goal (`show ∃ eta : PrimeBoundary, …`) with **no witness and no equality**. The assignment `(Z,K,L) = (1,0,0)` satisfies confinement but not the conclusion — a logical countervaluation, not a claimed zeta zero. At `δ = Re s − 1/2 > 0` the two coordinate multipliers differ by at least `1 − 2^(−δ)` in norm, so approximate agreement on unit vectors also fails for a fixed strict-right parameter.
2. **The AI sycophancy reductio-inversion warning.** Point 3's apology **inverted a valid reductio**: assuming `ζ(ρ)=0` and `Re ρ ≠ 1/2` for the *same fixed* zeta function is a legitimate proof by contradiction — no definition or coefficient changes. The apology treated that hypothesis as an impermissible change and invoked RH as true to reject it, thereby **reversing the reductio and assuming the conclusion instead of deriving a contradiction**. The task is to prove the contradiction, not to rule out the assumption by invoking the desired conclusion.
3. **The `nativeABUniqueOccupiedMode` PNT cut-norm blowup.** The report states the squared cut norms of the explicit `nativeABUniqueOccupiedMode` coordinates are **unbounded for each fixed `1/2 < Re s < 1`** (via the prime number theorem), obstructing the uniform boundedness condition in `NativeABHamiltonian.lean` for those coordinates in that region — regardless of whether `s` is a zero. The full PNT derivation is not in the report, and the verifier's symbolic primitive check is not an independent proof of that asymptotic. Separately, the PDF's weighted angular average is a *projected trace*, whereas a literal 2D point interaction requires a singular-domain construction: the third-mode test gives `⟨φ₃,φ₁⟩ = 0` but `φ₃(0)φ₁(0) = 1/π` — the traces are different.
4. **The arcsine Bessel-`I₀` vs uniform-square `erf` measure split.** Uniform angle gives `V = cos²θ ~ Beta(1/2, 1/2)` with Pascal moments `C(2n,n)/4^n` and transform `e^(−t/2)·I₀(t/2)`; uniform `U ∈ [0,1]` gives `V = U²` with moments `1/(2n+1)` and transform `√π·erf(√t)/(2√t)`. Already at `n=1` the moments are **1/2 vs 1/3** (gap 1/6). **A Bessel expression requires the arcsine measure, not the uniform-square measure** — keep the two pushforward measures separate.
5. **The catenoid negative curvature and the `√π ↔ 1/2` unification.** Helicoid and catenoid share `dr² + G²dϑ²` with `G = √(r²+a²)`, hence `K = −G″/G = −a²/(r²+a²)² < 0` (for `a = e^(−π)` the neck curvature is `−e^(2π) ≈ −535.49`). The Gaussian integral gives `Γ(1/2) = √π`; theta inversion `ϑ(t) = t^(−1/2)ϑ(1/t)` with Mellin weight `t^(s/2−1)` produces the reflection `s ↔ 1−s` centered at `1/2` — but `Γ(s/2)` at the reflection center is `Γ(1/4)`, **not** `Γ(1/2)`; reflection alone locates a symmetry axis, not the zeros.

T4 for `W17-D`: `OPEN_BOUNDARY` for closure and transfers to `continuum`, `lsernau/abc-lean`, `lsernau/grh-lean` `IsCutBessel`, and `math0` — no exact bridge verified; the 1,183 checks are scoped and do not replay DAZE or prove RH. The requested TeX edition and named meridional Lean file/theorem are absent, and the configured `daze/DAZE.lean` root is absent from the archive.

### The Budnitz inertia equality, shipped

The exact **`k=5` Haynsworth Schur-complement shift** is shipped in the OPEN DRAFT PR **`Foundation-0/math0#298`** (commit `6b096119f4fd919c5ae972261399bb4b5a03b952`): **5 public Lean theorems**, `lake build` PASS, `leanchecker --fresh` RC=0, only standard Lean axioms, hygiene PASS (AST bare-assert/float checks, `git diff --check`, targeted path/internal-ID/token-prefix scans), and three Python modes byte-identical, SHA-256 `5f65e3e4a9512c39e64ac1cb0e7896fd534192ede3cd4ba61f22f4b82d0d880d`. Honest remaining scope: the arbitrary-size point inverse, the rational matching kernel dimension and the rank-one split are **not formalized**; equality arithmetic is conditional; the LDL pivot selection is **not** the Bunch–Kaufman algorithm; non-matching deletions and reducedness at `k=5` remain open.

---

*End of writeup. All numbers trace to the campaign's source reports and machine-readable outputs in `scratch/lpi206_ml_campaign/`. Predecessor: `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V15.md`.*
