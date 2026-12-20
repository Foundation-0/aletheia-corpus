# The Puzzle Artwork Emerging Inside Neural Networks
## An Exploratory Writeup for Raz — LPI-206/207 ML Wave, Single-Pass Synthesis

*Grounded strictly in the on-disk receipts and reports of `scratch/lpi206_ml_campaign/` (T1, T2, T3, T4, W2B, W2C) and the live W3-A Cartan probe. Every number below is a measured value from those files, not an estimate.*

---

## 1. The Big Picture: The Puzzle Artwork Emerging Inside Neural Networks

If you spread all six tracks of this campaign on a table, they look like unrelated experiments: a byte-level weight diff of a looped MoE model (T1), a full 24-layer quantization anatomy (W2B), an activation-space tomography suite (T3), a cross-architecture replication (W2C), a bag of optimizer theorems (T2), and a quantization engineering unlock (T4). But they are pieces of **one picture**, and the picture is this:

> **A trained transformer is a cathedral built on the hypersphere $S^{d-1}$: a long nave of near-isometric, almost purely angular rotations, flanked by two singular gates — an entry whitening gate and an exit readout gate — where all the geometric "work" (norm resets, rank-1 concentration, distortion) happens. Post-training and quantization are weather on this building: they erode the gates, never the nave, and never flip its orientation.**

Here is how the pieces snap together, with the numbers side by side:

**The nave (T3, verified on 4 Qwen checkpoints).** Mid-stack residual updates are **83–89% angular** on $S^{d-1}$ (mean radial fraction 0.107–0.167), with bi-Lipschitz condition numbers **κ = 1.06–1.71** — near-isometries — and dyadic singular-value entropy **H = 0.65–1.05 nats** spread across 7–9 octave bins. The residual stream predominantly *rotates* rather than grows or shrinks.

**The two gates (T3, the campaign's strongest live statistical result).** Entry whitening (T1–T3) reaches **κ = 15.5–43.9** with radial fractions up to **0.97** and relative update norms **15–33×**; the exit readout approach (T21/T26) has **κ = 8.3–10.4**, contraction ×0.12–0.25, radial 0.79–0.91. Three independent operators — κ, radial fraction, and dyadic entropy collapse (H → 0.001–0.05 nats, rank-1 dominated) — **co-localize perfectly** at these transitions.

**The weather (T3).** Both SFT and 4.5-bpw quantization drift **concentrate at the high-κ gates**: quantization drift depth-partialled Spearman **ρ = 0.7071, p = 0.001996**; SFT drift partialled **ρ = 0.4641, p = 0.00998** — while mid-stack drift sits at 0.0001–0.0008. And neither intervention ever flips chirality: **0/54 improper reflections**, with the detector proven sensitive (injected reflections caught at rate 1.0 while CKA stays blind to 9.99e-16).

**The weight-space mirror (W2B, on Inkling-2-Mini).** The same three-regime law appears in *weights* rather than activations: expert ΔW matrices undergo **norm-preserving** (norm ratio 1.007–1.011), large-angle (**43.4° → 32.6°**) drift whose perpendicular fraction is **87.1%** at L0, with pairwise-orthogonal, full-rank (**r_eff ≈ 1268–1385**) expert updates and monotonically rising specialization Gini **0.052 → 0.140** — while the loop controllers are low-rank (**r_eff ≈ 60**) and the loop-entry attention **r_eff ≈ 330**.

**The hyperbolic surprise (W2C).** Across four architecturally distinct models, the token point-cloud has tiny Gromov hyperbolicity **δ ≈ 0.014–0.020** and **0/103** positive spherical excess — a hyperbolic *tree-like* cloud — even though the layer-to-layer *updates* are 79–96% angular motions **on** $S^{d-1}$. Section 3 explains why this is not a contradiction.

**The mathematical toolkit (T2).** Every piece of this picture has a working optimizer behind it: the dyadic $2^j$ gauge with Schur-complement feedback (zero pre-pack drift), the HoloLoop-FERN contraction with bi-Lipschitz bounds, the hybrid page-view+dyadic+rank-r braid (wins 24/24 by six orders of magnitude), and the REINFORCE-K-Band variance collapse (~667,000×).

**The payoff (T4).** All of it converges on the Muse Glimmer 1.5 flagship: **6.5100 → 4.4765 bpw** via Dyadic-PC-WSC-Schur with Two-Gate-Cathedral-informed bit allocation (5-bit at layers 0, 1, 50, 51; 4-bit in the nave).

The rest of this writeup walks the artwork piece by piece.

---

## 2. The Two-Gate Cathedral — and How Cross-Family Testing Refined It

### 2.1 Track 3's Qwen discovery

The original discovery (T3) was on four Qwen2.5 checkpoints (0.5B base, 0.5B Siliquant 4.5 bpw, 1.5B base, 1.5B Instruct), 32 prompts, mean-pooled states. The fingerprint:

| Regime | κ | radial fraction | dyadic H | relative update norm |
|---|---|---|---|---|
| Entry gate (T1–T3) | 15.5–43.9 | up to 0.97 | collapses to 0.001–0.05 | 15–33× |
| Mid-stack nave | 1.06–1.71 | 0.002–0.05 | 0.6–1.05 nats | 0.01–0.05 |
| Exit gate (T21/T26) | 8.3–10.4 | 0.79–0.91 | collapses | 0.79–1.07 |

The killer detail: the mismatched-pairing null explodes to κ ~ 10²–10⁵, so real layer maps are **30–100,000× closer to isometric than chance pairing**. This is not "layers are sloppy"; it is "layers are *deliberately* near-isometric." And drift concentration at the gates survives depth-partialling (ρ rises from 0.613 to **0.7071** when depth is partialled out — depth confound *rejected*).

### 2.2 W2-C's cross-family refinement

W2-C then tested the cathedral hypothesis across **four distinct architectures**: Qwen2.5-0.5B (Q), SmolLM2-360M (S), Qwen2.5-1.5B (L), and Hone-0-v2-600Cell-Muon-125M (H) — a looped, Muon-trained, 600-cell-coded model. 64 prompts × 5 token states, n=320.

**What survived (the asymmetric, entry-dominant cathedral):**

- **Every token cloud peaks at T1 or T2.** Peak κ: Q 11.29@T1, S 24.90@T1, L 6.70@T1, H 12.11@T2. The entry gate is universal; it is the *first* thing a network does to raw embeddings.
- **Angular majority everywhere on average:** 0.963 (Q), 0.850 (S), 0.925 (L), 0.794 (H) of update energy transverse to the input state.
- **Paired states preserve distance ratios better than mismatched states at all 99 transitions** (real κ ≪ null κ in every model).

**What got refined — and this is where the artwork got sharper:**

- **The second gate is instrument-dependent.** Under mean-pooling, Q and L show clean exit gates (pooled radial 0.787 and 0.911 at the final transitions); under token clouds the exit radial appears only in S (0.998 at T31) and H (0.9996 at T14). The honest conclusion: **entry-dominant, exit-variable** — the entry whitening gate is the robust universal feature; the exit readout gate depends on where you read the state.
- **Hone-Muon looks different, and that difference is informative.** Hone uses **5.5× more radial motion** than Qwen (radial fraction 0.206 vs 0.037 token-cloud average), its mean-pooled κ profile is flat (peak only 1.63), and its shared block 2 shows κ = 12.11 on first call dropping to **1.299 on reuse** — product 15.74, *not* the naive repeated-peak estimate of 146.75. A looped block that sits near the gate on first pass but relaxes to near-isometry on reuse is exactly the "compose gracefully" regime T3 predicted for looped models (per-pass κ ≈ 1 ⇒ bounded distortion under iteration).

**What was honestly falsified (and deepened understanding):**

- **"Two universal κ > 10 gates per model" — falsified** (0/6 pairs pass all three depth profiles; H loses its only hit under pooling).
- **"Rank ≤ 8 behavioral section" — falsified at token level** (0/103 layers qualify at rank ≤ 8; first qualifying ranks are mostly 16–32, with 67 misses). The muat quotient-section *does* work across all 4 models at fixed n=320 (R² = +0.708/+0.685/+0.432/+0.569 vs shuffled nulls −0.50/−0.46/−0.38/−0.53), but it needs **rank 16–32+**, not ≤ 8 — and a family-only control (predict each prompt by its family mean) beats even the best individual layer in Q, S, and H, so no calibrated muat p-value is claimed. This is the campaign's best example of a falsification that *refined* rather than killed the idea.

---

## 3. The Paradox of Hyperbolic Trees Moving on a Hypersphere (CAT(0) meets S^{d-1})

This is the most counterintuitive piece of the artwork, and the resolution is a change of **what object** you are looking at.

**The two measurements, side by side:**

- **Updates are spherical:** layer-to-layer residual updates Δh are **79–96% angular** — transverse to the input state h on $S^{d-1}$ (W2C token clouds: Q 0.963, S 0.850, L 0.925, H 0.794 angular). Each step mostly *rotates* the state vector without changing its norm.
- **The point cloud is hyperbolic:** the 320-state token cloud at any layer has Gromov hyperbolicity **δE ≈ 0.0136–0.0204** (Q 0.0189, S 0.0204, L 0.0169, H 0.0136) and spherical-excess Ptolemy terms **PE, PS ≈ −1.0**, with **0/103** layers showing positive mean spherical excess (all upper-tail p = 1). Small δ means four-point configurations look **tree-like** — the geometry of a hyperbolic space / CAT(0)-ish object, *not* a round sphere.

**Why there is no contradiction.** The resolution is that these are two different geometric objects at two different levels:

1. **The updates live in the tangent space.** An angular update is a vector in $T_h S^{d-1} \cong h^\perp$ — the tangent space of the sphere *is* a flat Euclidean space. Rotating a vector on $S^{d-1}$ by a small transverse step is, locally, flat Euclidean motion. So "79–96% angular" is fully consistent with flat, even tree-like, local geometry.

2. **The point cloud's intrinsic metric is what δ measures.** Gromov hyperbolicity δ is computed from *pairwise distances within the cloud* (256 sampled quadruples per layer). A cloud of token states can be tree-like in its distance geometry while each individual state is constrained to lie on a sphere — these are different statements: one is about the *metric among points*, the other about the *direction of motion between layers*.

3. **The unifying geometric object: a hyperbolic tree embedded in (or transported along) the hypersphere.** The picture that fits all the numbers: token representations form a **hyperbolic tree point cloud** (δ ≈ 0.014–0.020, no positive spherical excess — 0/103), and the network **transports this cloud through depth by angular updates on $S^{d-1}$** — near-isometric rotations (κ ≈ 1.1–1.7) that preserve the cloud's shape (paired states keep distance ratios better than mismatched ones at all 99 transitions) while re-orienting it. The sphere provides the *stage* (norm-preserving rotation bundle); the tree provides the *content* (hierarchical, tree-like semantic structure). This is precisely the kind of object where CAT(0)/hyperbolic intuition and $S^{d-1}$ angular intuition must be used at different levels — and it is exactly why the T2 optimizer bridges (abc/CAT(0) for the flat tangent calculations, $S^{d-1}$/HasFullNorm for the spherical updates) both appear in the same campaign without contradiction.

The honest caveat from W2-C's why-peel: small sampled δ is a screening flag, not a proof of CAT(0) or negative sectional curvature (a finite cloud need not be geodesic; concentrated distances also give small gaps). The T4 falsifier named there — comparing against Euclidean clouds matched for spectrum, norms, and prompt clusters — is the right next experiment.

---

## 4. Inside a Looped MoE Brain: Inkling-2-Mini's Three-Regime Post-Training Anatomy

Inkling-2-Mini is the campaign's looped MoE laboratory: 24 physical layers, hidden 2304, **128 routed experts with top-8**, and **3 passes through the shared core, layers 6–17** (half-open `core_start=6, core_end=18`). T1 diffed Base → Final (1244/1244 tensors matched; 760 changed; mean paired layer gap 0.2559, exact sign-exchangeability p = 1/4096). W2B then decoded all 24 layers of NVFP4 + MXFP8 expert weights for the full geometric anatomy.

**The three regimes (W2B, pooled over all experts):**

| Group | pooled relative shift | norm ratio | angle | mean expert Gini |
|---|---|---|---|---|
| Pre L0–5 | 0.7438 | 1.0111 | 43.4° | 0.0524 |
| Core L6–17 | 0.7056 | 1.0100 | 41.1° | 0.0873 |
| Post NVFP4 L18–19 | 0.6088 | 1.0079 | 35.3° | 0.1182 |
| Exit MXFP8 L20–23 | 0.5633 | 1.0071 | 32.6° | 0.1396 |

Three laws jump out:

1. **Norm-preserving angular drift (the "Three-Regime Post-Training Law").** Norm ratios are 1.007–1.011 everywhere — essentially unchanged norms — while angles are large (32–43°). The exact identity $||f-b||^2/||b||^2 = 1 + r^2 - 2r\cos\theta$ with r ≈ 1 gives, at L0, **12.9% parallel / 87.1% perpendicular** energy in ΔW: the updates are overwhelmingly *tangent* to the sphere of constant norm. The drift angle *decreases* monotonically with depth (43.4° → 32.6°) while the shift magnitude decreases — the post-training law is a norm-preserving rotation whose angular velocity slows toward the exit.

2. **Pairwise-orthogonal, full-rank experts vs low-rank controllers.** The 128 experts' ΔW matrices are **full-rank with r_eff ≈ 1268 (L0) growing to 1385 (L23)**, top-32 energy only ~5–6% — broad, high-dimensional, essentially independent drifts. Cross-expert cosine on 8,192 sampled coordinates: diagonal 0.723, max off-diagonal 0.046, **diagonal largest in 128/128 rows** (permutation p = 2e-5) — the drift is *diagonal* (each expert moves on its own), not a shared re-indexing. Mean off-diagonal tangent cosine is 0.0000341 — pairwise-orthogonal expert drift. Contrast the BF16 non-expert tensors: loop controllers (L6/L8 `k.forget_weight`) have **r_eff ≈ 60** (top-32 energy 61–64% — strongly low-rank steering), loop-entry attention (L5/L6 `wr_du`) **r_eff ≈ 330**. Three distinct update anatomies: **full-rank orthogonal expert diffusion (r_eff ~ 1300) vs low-rank controller steering (r_eff ~ 60) vs mid-rank attention (r_eff ~ 330)**.

3. **Monotonic Gini specialization.** The 128-expert delta-energy Gini rises monotonically through the regimes: **0.052 → 0.087 → 0.118 → 0.140**. Post-training doesn't just perturb experts — it *specializes* them, monotonically with depth, while preserving norms. That is the weight-space signature of the routing specialization the controllers (low-rank, r_eff ~ 60) are steering.

**Why L20–23 is 8-bit MXFP8.** The exit layers carry the highest Gini (0.140, most specialized) and the smallest drift angle — the most "committed" expert configuration — and the checkpoint stores them in MXFP8 (row-32 UE8M0 scales, provisional decode) while L0–19 experts are NVFP4 (E2M1 codes + E4M3 scales). The design intuition: the exit experts have converged hardest, so they can afford — indeed need — higher precision to preserve their specialized function; the early experts are still in flux. (Caveat from the report: format is confounded with depth, and the MXFP8 layout is provisional pending original-runtime validation.)

The T1 controller/router ratio (controller pooled shift 0.587 vs router 0.272, ratio ≈ 1.9–2.0; core/pre = 1.23, core/post = 1.50) fits the same story: **the loop core does the most post-training work, and within it the controllers move roughly twice as much as the routers** — low-rank steering signals written into high-leverage gate weights.

---

## 5. What Survived & What Got Honestly Falsified (muat, NeDO Chirality, Platonic Convergence)

This campaign's discipline — Law-3 (no finding without a matched null), Law-4 (no null without a falsification attempt), Law-5 (state what would falsify it) — produced some of its most valuable results as *sharp negatives*. Three deserve celebration:

**NeDO chirality: 0/54, and the apparatus is proven.** The live claim "post-training and quantization induce improper reflections (det Q = −1) between representation spaces" was **falsified**: across 29 + 25 layer-pairs, every cross-model map is orientation-preserving, the SO(k)-constrained Procrustes residual is *exactly equal* to the O(k) residual (the constraint never binds), and CKA ≥ 0.993. Crucially, this is a *true negative, not an instrument failure*: injected reflections were detected at rate 1.0 while CKA changed by < 1e-9 (the Gram blindspot, measured at 9.99e-16 under random O(k)), and the row-permutation null gives ~0.5 reflection rate (chance). **Consequence:** SFT and 4.5-bpw quantization act as proper rotations + near-identity scaling; chirality is an invariant of these interventions. This constrains every future alignment theory — Procrustes-style methods are not merely blind to reflections here; there are none to be blind to.

**Platonic convergence, quantified.** W2-C measured cross-family CKA between representation spaces at 16 rounded depths: **Qwen↔SmolLM2 CKA = 0.9527** — even higher than Qwen↔Qwen-1.5B (0.9414) — while both Hone pairs align less closely (**QH 0.7068, SH 0.6946**). The weak Platonic Representation Hypothesis survives in the form "shared prompt structure is compatible with cross-family alignment," with the honest caveats that unanchored determinant signs (86/192 negative) cannot establish learned chirality, and at k=32 the CCA saturates under permutation (two 32-dim subspaces in 63 dims must intersect). The Hone gap is itself informative: a looped Muon model with 600-cell coding organizes its representation space differently enough to show up in CKA.

**muat: works everywhere at n=320, but needs rank 16–32+ — and the family-control falsification is the sharpest result of the wave.** The fixed quotient-section decomposition (Obs = nearest-neighbor fiber predictor, Rep = dual-ridge linear probe, Sel = rank-r PCA readout) gives **E_rep < E_obs in all 4 models**, with R² = +0.708/+0.685/+0.432/+0.569 against shuffled nulls of −0.50/−0.46/−0.38/−0.53. But two honest falsifications sharpened it: (a) **rank ≤ 8 is dead at token level** (0/103; first qualifying ranks mostly 16/32, 67 misses) — the behavioral margin lives in a moderate-rank, not tiny-rank, subspace once you use real token states instead of mean-pooled ones; (b) **a family-only control beats the best individual layer in Q, S, and H** — so part of the "behavioral structure" is prompt-family identity, and no calibrated muat p-value is claimed. Compare T3's mean-pooled finding (rank-8 near-lossless in 0.5B, R² = +0.773/+0.923): the rank requirement is **instrument- and pooling-dependent**, which is exactly why the 1.5B mean-pooled negative R² (−0.249/−0.905, worse than its own null) was quarantined as an n=32/d=1536 instrument artifact rather than believed.

The pattern across all three: **a falsification that survives the why-peel sieve doesn't weaken the picture — it draws its boundaries.** Chirality is invariant (bounded claim). Behavioral sections are moderate-rank and family-contaminated (bounded claim). Platonic alignment is family-dependent (bounded claim).

---

## 6. From Pure Math to Working Optimizers (abc / Schur / S^{d-1} → Dyadic-SiliQuant v2, Hybrid Braid 24/24, HoloLoop-FERN, REINFORCE-K-Band)

Track 2 built exact bridges from the campaign's mathematical vocabulary to working optimizer components, and then — crucially — **killed the bridges that don't survive** (NO_MAP from abc to a quantization optimum; NeDO's Gram survives reflection so test invertibility directly; S220/222 additivity fails on 0.4+0.4 rounding; ideal FERN ray collision; continuous SmoothQuant gauge mismatch on 3235–3445 of 36864 stored entries).

**Dyadic-SiliQuant v2 — the gauge + Schur feedback pair.** The mechanism: rescale a linear pair (W, X) → (WD, D⁻¹X) with D = diag(2^{k_i}); a power-of-two gauge changes only exponents, so **cast-back mismatch = 0 and pre-pack output drift = 0** (the storage theorem: a multiplier exact on both unit operands must be a ratio of powers of two). The cost J = ||EX||²_F/N + 0.15||E||²_F is a CAT(0)-flat quadratic (midpoint inequality is *equality* here), minimized by **block Schur elimination**: process two columns B with free tail I, complete the square, R = M_II⁻¹M_IB, Λ = M_BB − M_BI R, and add e_B Rᵀ to the remaining target — the unique continuous optimum, telescoping over principal tails. The exact exponent law: with a_i = M_ii||Q_i||², b_i = Q_iᵀ(EM)_:i, switching between neighbor powers p and 2p happens at **linear distance 3p/2, not log distance √2·p**. Benchmarks (seeds 205–207): mean calibration J — PC 70.49, SQ 4.83, SQ-search 3.90, **D 4.09**, D-static 14.90; held error — SQ 2.63 best, D 2.96. **Why D-static fails without Schur feedback:** disabling the feedback makes D 3–4× worse (held 14.09 vs 2.96) — the gauge alone is not enough; the Schur-complement residual correction is what makes the dyadic gauge actually work. And an honest flag: D loses held error to SQ on seeds 206 and 207, so don't promote on calibration alone.

**HoloLoop-FERN v2 — why short loops shine.** The stabilized loop map T(h) = h + η(F(h) − h) with F(h) = x + ||x||·M·p_ρ(h), M = (I+λS)⁻¹W, S = I + BᵀB/2, is certified a contraction with Lip(F) = L = 0.64 < 1, giving bi-Lipschitz pair-ratio bounds [0.18, 0.82]^t and a finite-depth inverse (Faddeev–LeVerrier resolvent certificate, Cayley–Hamilton). At depth 16: Holo peak state norm **0.86** (vs Res 196,326 and RMS 19.1), gradient mean **2.3e-4** (vs Res 24,720), max Jacobian norm 0.0034. The catch, honestly reported: **depth-16 gradient collapse** (smallest singular value 4.17e-11) — the certificate explains *why short loops like Inkling's 3-pass core (layers 6–17, 3 passes) are the right regime*: iterate a near-isometric, contraction-bounded map a few times and distortion stays bounded; iterate it 16 times and gradients vanish. "Use short loops" is a theorem consequence, not a vibe.

**Hybrid braid — SOP-25 inversion of EXP-ML205-06.** Combining page-view permutation (an orthogonal involution, U = (I−P)/2 a projector) + dyadic row gains 2^{j_i} + rank-r residual adapter Ŷ = V + [(Y−V)H^{1/2}]_r H^{−1/2} beats standard LoRA **24/24 at equal transmitted bytes**, winning by ~6 orders of magnitude (r=2: 4.3e-8 vs LoRA 0.455; even beating the real rank-(r+1) LoRA tails 0.281), while dense-noise braids lose all 24. The mechanism: the discrete involution+gauge choices exactly minimize pre-adapter error in O(md), and the whitened rank-r projection captures the top-r squared singular values (trace maximum principle). Caveat: these are representational-fit panels with known targets; real held-out prediction gains are still required.

**REINFORCE-K-Band — 667,000× variance collapse.** Clipping the log importance ratio to ±ln(5/4) with the orthant projection B = min(0, A) on nonpositive rewards (Bᵀ(A−B) = 0 by disjoint support, checked over all 6,561 ternary panels) gives Var_q C ≤ (5/4 − 4/5)²/4 = **81/1600**. On the exact full-support test (p₁ = 1/16, q₁ = 1/4096): raw importance ratio variance **1445/91 ≈ 15.88** falls to **581405/24427626496 ≈ 2.38e-5** — a ~667,000× collapse. The honest price: bias (mean shifts 7/8 → 15355/16384) and flat gradients outside the band can stall recovery from large mismatches; record saturation before using the update.

---

## 7. How This Directly Drives Our Muse Glimmer 1.5 Flagship & Next-Gen Model Design

Everything converges on the Muse Glimmer 1.5 branch (`feat/dyadic-pcwsc-schur-cathedral`, commit 0d60297):

**The bit allocation is the Cathedral made concrete.** The Two-Gate Cathedral says distortion concentrates at entry and exit transitions and the nave tolerates aggressive quantization (mid-stack drift 0.0008 at 4.5 bpw). The T4 allocation implements exactly that: **layers 0, 1, 50, 51 (entry + exit) get 5-bit** codes for attention q/o/gate and MLP up/down/gate; **layers 2–49 (the nave) get 4-bit**; embeddings/LM head static 4-bit groups; vision 5-bit; K/V, norms, vision bridge stay BF16. Result: **6.5100 → 4.4765 bpw** (16,662,031,360 bytes over 29,776,626,688 parameters), 87.3 MB under the 4.50 bpw target — with **zero pre-pack drift** (seeded BF16 fixture: max absolute product difference 0) and the dyadic loss required to beat both identity-PC and searched-smoothing controls.

**The Schur feedback is the quantization engine.** 64-column groups, H = XᵀX/n + 0.15·mean(diag H)·I, identity + 27 three-bin exponent offsets searched on calibration loss only, two-column rounding with the Schur residual correction e(H_tt⁻¹H_tb)ᵀ added to remaining weights, BF16 scale refit only on strict improvement. This is T2's Dyadic-SiliQuant v2 operating inside the real model.

**The supporting cast.** DFlash: the cap-15 diagnosis is measured (1.4503× at 128-token C11 ring-buffer request, but **402/494 proposed tokens rejected** — wasted proposals; the 1.8× goal needs 19.33 tokens/s; a guarded sweep over caps 15/8/6/4 is specified, default stays 15 until measured). OCR: 12/12 bitmap fixtures pass oracle grading (live vision unmeasured). The H200 evaluation job is staged as a dry-run-passed, unsubmitted $7.50 command with strict gates (forward KL in [−1e-6, 0.07], 12/12 OCR, exact payload).

**Next-gen design principles extracted:** (i) non-uniform bit-width ranked by measured κ-profile (protect high-κ gates, quantize the near-isometric nave aggressively); (ii) adapter placement by κ-profile — exit-gate adapters buy the most behavioral change per parameter, mid-stack LoRA perturbs least; (iii) looped blocks must be calibrated per-pass (Hone block 2: κ 12.11 → 1.30 on reuse — measure, don't assume); (iv) short certified loops (HoloLoop L < 1) rather than deep iteration.

---

## 8. Live Frontier Right Now & Open Mysteries to Peel Next

**What's running right now (W3-A, `probe_w3a_cartan_circuits.py`).** The deep mechanistic cause inside the weights: the **Cartan Lie-algebra decomposition gl(d) = sym(d) ⊕ so(d)** applied to attention OV circuits M_l = W_O W_V. Two competing hypotheses, to be declared with zero confirmation bias:

- **H_Lie:** mid-stack OV operators carry elevated skew-symmetric energy ||M − Mᵀ||²_F/(2||M||²_F) > 0.5 — genuine so(d) rotation generators — vs symmetric sym(d) at the entry/exit gates. This would mean the cathedral's angularity is *written into the weights*.
- **H_Geometry:** OV is near-50/50 random and the 83–89% angularity emerges from high-dimensional concentration (random-direction null 1/√d) + pre-RMSNorm + hᵀΔh cancellation between Attn and MLP.

Probe A hooks Attn and MLP sub-blocks separately (radial/angular fraction, κ_attn vs κ_mlp, cos(Δh_attn, Δh_mlp) — cooperative, orthogonal, or antagonistic at gates?); Probe C measures sub-layer holonomy and tests real MLP neuron rows for **antipodal/Z2 involution pairs** (cos(w_i, −w_j) tail excess vs Gaussian nulls) — a direct test of the weird-silicon involution structure inside real pretrained weights, plus Base-vs-Instruct / FP32-vs-Siliquant comparisons of which sub-block and which Cartan component (sym vs skew) changes under SFT and quantization.

**Five open mysteries for the next iteration:**

1. **H_Lie vs H_Geometry — which one wins?** If skew-symmetric energy is genuinely elevated mid-stack, the angular cathedral is an architectural choice; if not, it's a high-dimensional emergent effect, and optimizer design should target the cancellation mechanism instead.
2. **The exit gate's instrument dependence.** Entry whitening is universal (peaks at T1/T2 in all 4 W2-C models); the exit gate appears under mean-pooling but not always under token clouds. What is the exit gate *when you read last-token states* — the T3-P2 named rerun?
3. **The hyperbolic tree, proven properly.** δ ≈ 0.014–0.020 is a screening flag; the named T4 falsifier (Euclidean clouds matched for spectrum/norms/clusters, geodesic comparison inequalities) will tell us whether token clouds are genuinely CAT(0)-ish or just concentrated.
4. **The rank of behavioral sections.** Rank ≤ 8 died at token level (0/103); what is the true rank once family effects are removed (leave-template-out splits, within-family permutations)? Does it scale with model size?
5. **Hone-Muon's anomalous radial budget.** 5.5× more radial motion, flat pooled κ, block-2 κ collapse on reuse (12.11 → 1.30): is the looped-Muon-600-cell architecture a *different* cathedral — entry gate only, radial-heavy — or is the measurement confounded by its recurrence and step modulation?

---

*End of writeup. All numbers trace to `RECEIPT_T1/T2/T3/T4/W2B/W2C.md` and the corresponding `REPORT_*.md` files in `scratch/lpi206_ml_campaign/`; the overarching why-peel synthesis is `scratch/portals/ml_wave_dec20/SOP27_WHY_PEEL_ML_WAVE_DEC20.md`.*
