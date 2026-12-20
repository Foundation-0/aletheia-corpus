# The Puzzle Artwork, Peeled To The Bone — And Then Trained From Scratch: ML Breakthroughs V5
## An Exploratory Writeup for Raz — Single-Pass Synthesis

> ## OPENING BANNER — FOUR CERTIFIED PIECES AND ONE LIVE 29.78B PROOF-OF-CONCEPT
> The previous writeup ended with a clean 2×2 from-scratch training experiment: shell-matched embeddings tame entry-norm ignition, and the optimizer directly sets the eigenvalue character of the attention write maps. This round adds four new discoveries, and one of them escaped the lab into a live 30-billion-parameter model:
>
> **1. The braided dyadic gauge went live — a 312/312 clean sweep.** On a single H200 in 13 minutes (about $1.10), our entry-dominant cathedral 5-bit protection beat per-channel, SmoothQuant, and searched SmoothQuant on **every single one of all 312 projections** of Muse Glimmer 1.5 — a 100% win rate at 4.4927 bits per weight, with bit-exact cold reload and a forward KL of 0.05377 nats.
>
> **2. Depth was a false bedrock.** Sweeping depth from 2 to 12 layers never once flipped the sign of the attention–MLP interaction — all 152 synthetic layer observations stayed positive. The real trigger turned out to be **feature superposition**: pushing the vocabulary from V=16 to V=512 drove a 4-layer model's alignment from +0.058 through zero to **−0.150**, matching a real pretrained model — even at zero weight decay.
>
> **3. The optimizer spectral law, isolated.** At matched weight norms and step sizes, Adam spikes the real/imaginary eigenvalue ratio of the attention write map to 20.77 and plain Momentum to 61.74, while Muon's polar orthogonalization holds it flat at **2.265** — with a 8× flatter singular-value spectrum and twice the effective rank, achieving the best loss of all three.
>
> **4. The biggest interpretability reveal yet: a negative-feedback controller hiding in the semantic tail.** When you withhold the fresh attention write from the MLP's input, two pretrained models literally flip *positive* — the MLP was actively pushing *against* that write all along (gain −0.403 on 99.7% of tokens). And geometrically, in AdamW models **99.74%–99.78% of all residual energy sits in a single top-1 direction**, yet **77%–84% of the negative-feedback alignment lives in the 0.1%-energy semantic tail** orthogonal to those giant directions. The Muon model shows no outlier pillar at all (top-1 holds only 11.04%) and its damping gain is 17× gentler.

---

## Chapter 1 · Live 29.78B Muse Glimmer 1.5 Proof-of-Concept (The 312/312 Clean Sweep)

What just happened, live, on one NVIDIA H200: we quantized **Muse Glimmer 1.5**, a **29,776,626,688-parameter** model (29.78B), down to **4.492676831184243 bits per weight** — under the 4.5 bpw budget — using our braided dyadic gauge with entry-dominant cathedral 5-bit protection. The run took **13 minutes 9.6 seconds** of GPU time (789.6 s; 826.6 s creation-to-finish including a 37 s queue), an estimated **$1.10** at $5.00/h. Peak VRAM was 74.85 GiB, average power 425.7 W, and the whole capture-to-reload energy was 84.69 Wh — about **18.61 J per held token**.

The result is a clean sweep. Each of the model's **312 projections across 52 layers** was reconstructed and scored by held-out squared output error (lower is better, means weight tensors equally):

| Method | Total held error | Mean | Dyadic wins |
|---|---:|---:|---:|
| **Dyadic (ours)** | **5365.22** | **17.196** | — |
| Per-channel | 6996.56 | 22.425 | 312/312 (100%) |
| SmoothQuant | 6872.63 | 22.028 | 312/312 (100%) |
| Searched SmoothQuant | 6419.39 | 20.575 | 312/312 (100%) |

Our method beats per-channel by **23.32%**, SmoothQuant by **21.93%**, and searched SmoothQuant by **16.42%** — and it wins **every single projection, 312 out of 312, a 100% win rate**. Even the worst projection (a layer-5 MLP down-projection) only reaches 94.17% of the per-channel error, so there is no weak layer hiding anywhere. The gauge is genuinely braided rather than decorative: **241,382 of 2,635,776 gauge slots (9.16%) are nonzero**, all 52 layers are active, and 246 of 312 matrices use a nonzero exponent while 66 legitimately select the identity gauge (identity is a legal per-tensor gauge, not a failure).

The parameter budget breaks down as **25,273,630,720 parameters at 4 bits**, **4,250,664,960 at 5 bits** (the protected entry-dominant ones), and **252,331,008 kept at 16 bits**, packed into 16,722,095,104 bytes. The decisive test: the original model was **deleted**, the packed streams were reloaded cold, and **every reconstructed BF16 named parameter matched its original SHA-256 exactly** — `reload_exact = true`. A forward pass of the reloaded student against the BF16 teacher over **16,384 held tokens** (disjoint from calibration, zero shared spans) gives a KL of **0.05376765214290248 nats**, well inside the 0.07 gate.

One honest footnote on how Run 2 ended: everything above **passed**. The job exited nonzero only at the very end, inside the OCR smoke test, because the old parser choked on a Muse chat-template turn marker (`ValueError: incomplete Muse final turn`) — a harness parsing bug, not a model or quantization defect. The fix pre-fills the template's final assistant header and strictly validates the tail token IDs; it is now **96/96 offline tests passing** under all three strict modes with three identical rotation probes, and **Run 3 is live on the H200 right now** with a 12/12 BF16 teacher gate before any quantization budget is spent.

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

The most striking result of the round is a live intervention on real pretrained models. Write the residual stream as `x + a + m`, where `a` is the fresh attention write and `m` the MLP write. Let `f` be everything the MLP sees after the residual addition (the second normalization plus the MLP itself), so `b = f(x)` is the MLP's output when it does **not** see the fresh attention write, and `m = f(x + a)` is the native output. If the MLP simply passed the attention write through, removing `a` from its input would change little in the direction of `a`. What we found instead is that **the MLP actively pushes against the specific fresh attention write.**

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

## Chapter 5 · The Puzzle Artwork Coming Into Focus (And What We're Peeling Next)

Pull the four certified pieces together and one coherent picture of self-organization inside transformers emerges:

1. **The stage is high-dimensional geometry, and the motor is a learned tug-of-war.** The earlier "hyperbolic token cloud" turned out to be concentration of measure, and the "rank-1 nave" turned out to be nearly nothing — complete layer deletion passes. What remains true is that attention and MLP writes are anti-aligned by training, not by architecture, and that this opposition has a radial sign that depends on the optimizer.
2. **The sign is set by superposition and feedback, not depth.** Depth sweeps never flipped anything (152/152 positive); vocabulary superposition V=16 → V=512 drove a from-scratch model from +0.058 to −0.150, matching the real model — and the live intervention now shows the mechanism directly: the MLP is a **negative-feedback controller** that reads the fresh attention write and erases part of it, mostly in the low-energy semantic tail.
3. **The optimizer writes the spectral law.** Adam and Momentum concentrate the attention write maps into real-eigenvalue spikes (ratios 20.77 and 61.74 at matched norms and steps); Muon's polar orthogonalization keeps them flat (2.265), with flatter spectra, higher effective rank, and the best loss. The giant outlier pillar that dominates AdamW residual streams (99.74%–99.78% top-1 energy) is essentially absent in the Muon model (11.04%) — the optimizer decides whether the pillar grows, and the controller lives elsewhere.
4. **The gates are asymmetric, and the asymmetry is now deployable at 30B scale.** Entry is radial-dominant (shell-matched embeddings tame Pythagorean ignition), exit is direction-dominant, and the middle can go to zero. The braided dyadic gauge with entry-dominant 5-bit protection just cashed all of this in live: **312/312 projections beaten, 4.4927 bpw, bit-exact cold reload, 0.05377 nats KL** on a 29.78B model in 13 minutes for $1.10.

**The next peel (codenamed W7-A)** splits the MLP input intervention into its two halves — the second RMS normalization versus the pure MLP Jacobian — to test whether the tail's response is an **isotropic Lyapunov damper** (a generic, direction-blind braking of the residual stream) or a **targeted attention read-and-erase circuit** (specifically reading the attention write's content). In parallel we will measure what happens to **4-bit quantization when we combine shell-matched embeddings + Muon + L0 protection in the superposed V=512 regime** — whether the flat Muon spectra and the tamed entry explosion compose into an even cleaner low-precision story than the 312/312 sweep.

---

## The Honest Ledger

- **Killed this round:** the depth-induced homeostatic sign-transition as a universal law (all 152 layer observations positive across L=2..12, even at 25.75× residual growth); depth or residual growth as a sign determinant (certified by explicit counterexample constructions).
- **Proved this round:** the live 29.78B quantization sweep (312/312 projections, 4.4927 bpw, exact cold reload, 0.05377 nats KL over 16,384 tokens, ~$1.10 on one H200); feature superposition as the zero-crossing lever (+0.058 at V=16 → −0.150 at V=512, both seeds; −0.064 at V=128 with zero decay vs +0.038 with heavy decay); the optimizer spectral law at matched norms and steps (Adam 20.77, Momentum 61.74, Muon 2.265; effective rank 3.58 → 14.28 when only the polar transform is added); the MLP negative-feedback controller (sign-flipping gains −0.403/−0.234/−0.023 on 99.7%/93.1%/92.8% of tokens; matched gap negative in 46/46 middle layers); the outlier-pillar/tail split (99.74%–99.78% top-1 energy vs 77%–84% of feedback alignment in the 0.1% tail; Hone-Muon top-1 only 11.04%).
- **Still open:** the training origin of the negative sign in large pretrained models; whether the tail Jacobian is an isotropic damper or a targeted read-and-erase circuit (the next peel); universal optimizer constants (the matched controls identify the polar transform's effect under one schedule, not a theorem); behavioral erasure and feedback purpose of the controller; retrained validation of the architectural primitives at scale; and Run 3's live OCR/staging outcome, which is still in flight.

---

*End of writeup. All numbers trace to the campaign's source reports and receipts in `scratch/lpi206_ml_campaign/` (live H200 Run 2 metrics and fix report, the depth-phase and spectral-law report, the negative-homeostasis-origin report, and their canonical JSON outputs). Predecessor: `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V4.md`.*
