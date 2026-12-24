# The Puzzle Artwork, Rebuilt From the Inside: ML Breakthroughs V2
## An Exploratory Writeup for Raz — LPI-206/207 ML Wave, Single-Pass Synthesis

*Grounded strictly in the on-disk receipts and reports of `scratch/lpi206_ml_campaign/` (T1–T4, W2B, W2C, W3-A, W3-B, Glimmer Braid) and the W4-A master-peel prompt. Every number below is a measured value from those files, not an estimate. This writeup is a standalone master narrative: V1's cathedral framing is preserved and now rebuilt with the causality, the Lie algebra, and the live scalpel.*

---

## 0. What Just Broke Open Since V1 — The Big Plot Twists

V1 ended on a hypothesis: *the hyperspherical cathedral's angular nave might be written into the attention weights as skew-symmetric Lie-algebra rotations (`so(d)`), with entry/exit gates doing the radial work.* W3-A and W3-B then went looking for that signature — and the universe answered with something stranger on **both** counts.

**Plot twist 1 — The Cartan Shock (W3-A).** We expected mid-stack attention `W_O W_V` operators to be rotation-dominated (skew-symmetric `so(d)` energy > 0.5). **Wrong.** Across 4/4 models the mid-stack OV product is **57.6–59.2% symmetric `sym(d)`** — copy/projection-like operators, *not* rotations (measured head skew energy 0.408–0.424 vs a Gaussian random-product null of ≈ 0.499). Worse for our theory: the strict "high-dimensional concentration does it for you" alternative **also failed 0/4**. So the angular cathedral is written into the weights as something other than rotations — and no simple algebraic story explains it yet.

**Plot twist 2 — Attention and MLP are fighting, not cooperating (W3-A).** The hypersphere is not maintained by any single component. Mid-stack, the attention update and the MLP update are **anti-aligned**: `cos(Δh_attn, Δh_mlp) = −0.14 to −0.24`, with radial corrections **negatively correlated** (`radial corr = −0.17 to −0.45`). Each sub-block's radial push is partly cancelled by the other's — a dynamic tug-of-war that *holds the norm steady*. And instruction tuning **tightens the rope**: Instruct−Base makes both sub-blocks slightly more radial (+0.0045 attn / +0.0088 MLP) while pushing the attention–MLP cosine further negative (−0.0095) — SFT winds the homeostat tighter, it does not relax it.

**Plot twist 3 — The Causal Cathedral Surgery (W3-B).** We finally reached inside live forward passes and *cut wires*: zeroing radial updates, clamping norms, deleting angular components, swapping in matched random tangents, and compressing layers to rank-*r* bow-ties. Four wild things fell out:

1. **Entry "Sphere-Lock" Catastrophe vs Muon Calm.** Clamping `||h||` at the first 3 layers destroys AdamW transformers — **Qwen 0.887 nats, SmolLM2 1.269 nats**, nearly as bad as killing the *entire angular update* (1.405 / 1.313 nats) — yet it is **45×–270× worse than just removing the 1D radial projection** (`radial-zero`: 0.019 / 0.0047 nats). Yet in our `Hone-0-v2-600Cell-Muon-125M` the same `sphere-lock` barely leaves a scratch: **0.0055 nats, ~200× calmer**. Same intervention, two architectures, opposite worlds. The geometry: Pythagorean norm ignition vs spherical calm (Section 3).
2. **The Exit Inversion.** At the last 3 layers the relationship *flips*: a single random tangent direction does **4.7×–7.5× MORE causal damage than the radial direction** (radial/tangent = 0.211 for Qwen, 0.133 for SmolLM2), because the Final RMSNorm mods out radius while the exit fans out into vocabulary space. Entry is radial-dominant; exit is tangent-dominant. The cathedral is asymmetric — and now we know it *causally*, not just statistically.
3. **The Mid-Stack Collective Paradox.** Removing radial updates at any ONE middle layer barely hurts (0.003–0.004 nats, less than a random tangent!). Yet removing radial updates across ALL middle layers *jointly* collapses predictions — **SmolLM2 0.900 nats / 25% argmax flips, Qwen 0.153 nats / 37.5% flips** — while Hone-Muon stays **43× calmer (0.021 nats)**. Locally invisible, collectively load-bearing. KL has no additive composition guarantee; the middle is a distributed constraint satisfaction, not a pile of independent screws.
4. **The Bow-Tie Causal Rank Collapse.** Mid-stack layers can be compressed to **rank 1** (`L1, L8, L16` in SmolLM2; `L6, L9` in Hone) with < 0.05 nats KL, while Entry `L0` (`rank 16–64`) and Exit `L23/L31` (**miss through rank 64 — no tested rank passes!**) demand huge rank — even though > 97.8–99.9% of update *energy* survives at rank 64. Spectral energy and behavioral fidelity are different currencies.

**Plot twist 4 — The Flagship Goes Live (Glimmer Braid).** The braided Moissanite-Labs + Dyadic-Cathedral Muse Glimmer 1.5 — `PC-WSC` + batched dyadic Schur + `DRQ` BF16 refit + 5-bit Cathedral protection at layers `0/1/2/50/51`, with Walsh-128 cleanly falsified and dropped — improved synthetic error **−12.39%** and KL **−13.18%** at **4.49 bpw**, and is **currently executing live on H200** (`ahrazzle/6b280f251ba84414f287d486`). Section 6 has the full ledger.

---

## 1. The Cartan Shock: `gl(d) = sym(d) ⊕ so(d)` Strikes Back (W3-A)

### 1.1 The experiment

The V1 hypothesis (`H_Lie`) was clean Lie theory: any real matrix decomposes as `M = S + K` with `S = (M+Mᵀ)/2` symmetric and `K = (M−Mᵀ)/2` skew-symmetric, and `‖M‖²_F = ‖S‖²_F + ‖K‖²_F`. Pure `so(d)` generators are rotations; pure `sym(d)` operators are copy/projection/stretch. If the cathedral's 79–96% angular mid-stack motion came from attention `OV` circuits acting as rotation generators, mid-stack OV should be **skew-dominant**. The probe (`probe_w3a_cartan_circuits.py`, seed 207, 24 prompts × 4 positions = 96 states/model, FP32 forward / FP64 summaries, four cached checkpoints: Qwen2.5-0.5B, SmolLM2-360M, Qwen2.5-1.5B, Qwen2.5-1.5B-Instruct) also tested the rival `H_Geometry`: that angularity is just high-dimensional concentration + pre-RMSNorm + Attn/MLP cancellation, with OV near 50/50 random.

### 1.2 The result: both hypotheses die, and the survivor is a tug-of-war

**The OV operators are more symmetric than random — not skew-dominant.** Mid-stack head skew energy (doubled-denominator convention, where ≈ 0.5 skew ≈ random isotropic):

| model | head skew mid | summed skew mid | Gaussian null |
|---|---:|---:|---:|
| qwen05 | 0.41201232 | 0.43692278 | 0.49932157 ± 0.00085 |
| smollm2 | 0.42393349 | 0.46217277 | 0.49959796 ± 0.00068 |
| qwen15 | 0.40762169 | 0.44992060 | 0.49965105 ± 0.00050 |
| qwen15i | 0.40764492 | 0.44995919 | 0.49958530 ± 0.00048 |

Every measured head sits **below** the Gaussian product null — i.e. the trained `W_O W_V` is **57.6–59.2% symmetric** (1 − 0.408…0.424), copy-like rather than rotation-like. The pre-registered discriminators declared **neither** hypothesis supported, **0/4 models** for both `H_Lie` and strict `H_Geometry`. (Honest fine print from the report: the summed static operator omits attention scores, token mixing, biases, RMSNorm and nonlinearities — it is not the full attention Jacobian; the doubled-denominator skew number is not a fraction; null SDs are dispersions, not standard errors.)

**But the live dynamics tell the real story: antagonism.** Probe A hooks the Attn and MLP sub-blocks separately. Mid-stack, both are predominantly angular individually (full-update angular fraction mid-zone: **0.9705 / 0.9184 / 0.9651 / 0.9628**), yet:

| model | mid cos(Δh_attn, Δh_mlp) | mid radial corr | mid radial attn / MLP |
|---|---:|---:|---:|
| qwen05 | −0.16957495 | −0.16550732 | 0.0536 / 0.0222 |
| smollm2 | −0.14295274 | −0.44884667 | 0.0670 / 0.0868 |
| qwen15 | −0.23400754 | −0.31755837 | 0.0974 / 0.0286 |
| qwen15i | −0.24411033 | −0.34332197 | 0.1042 / 0.0338 |

The negative cosine means the two sub-block updates *oppose* each other in direction; the negative radial correlation means when one pushes the norm up, the other tends to pull it down. **The hypersphere is maintained dynamically by Attention and MLP actively fighting each other** — a homeostat, not a rotation engine. Mid-zone norm growth confirms the calm: **1.078–1.085×** per layer, after entry growth of **4.10–5.99×**.

**Instruction tuning tightens the tug-of-war.** Qwen 1.5B Instruct − Base (different checkpoints, not a controlled intervention — caveat): mean signed Δ radial fraction **+0.0044580485 (attn)** and **+0.0087536647 (MLP)** — both sub-blocks push slightly more radial — while mean Δ `cos_attn_mlp` is **−0.0094589675**, i.e. *more negative*: the opposition strengthens. OV skew deltas are tiny (**+1.82e-05 / +4.19e-05**), with the symmetric fraction moving by the opposite sign. SFT does not rewrite the Cartan decomposition; it winds the homeostat.

**The antipodal census: structured weights, no global involution.** Probe C hunted Z₂/antipodal neuron pairs in real MLP rows (384 observed rows, 73,536 unordered pairs). There ARE excesses over the isotropic null — max antipodal cosine **0.89299655** (SmolLM2 L16 `down_proj_T`, with 23/7/3 pairs at thresholds 0.3/0.5/0.7) and **0.58123111** (Qwen L0 `down_proj_T`) — but **0/36 mutual nearest-antipodal pairs at 0.9**, in both observed and null data. The Poisson-model p-values (down to 2.77e-283) are **not calibrated** (shared rows, multiple thresholds/matrices/layers inspected, underflow-to-zero in JSON). Honest verdict: structured, anisotropic weights — but no certified function-level symmetry. And one instrument warning: the shuffled-κ nulls came out around **10¹⁴–10¹⁵**, a numerically broken null (Gram-distance cancellation near zero) that the report quarantines rather than believes.

**The shock, stated plainly:** the angular cathedral is NOT written as Lie-algebra rotations in the OV weights, and it is NOT explained away by random high-dimensional concentration either. What the weights do contain is (a) symmetric, copy-like OV products and (b) a live Attn-vs-MLP antagonism that holds the norm. The *cause* of the angularity — RMSNorm, concentration, cancellation — remains **untested causally**. That is exactly what W4-A goes after (Section 5).

---

## 2. The Causal Cathedral Surgery: Cutting Wires Inside a Live Forward Pass (W3-B)

### 2.1 The instrument

`probe_w3b_causal_cathedral_surgery.py` hooks actual block inputs/outputs on three frozen checkpoints (Qwen2.5-0.5B, SmolLM2-360M, Hone-0-v2-600Cell-Muon-125M), 16 diverse prompts, FP32 eager with FP64 geometry and full-vocabulary log-softmax. At 16 endpoints it performs four matched edits at each block call, writing `x = r·u`, `Δ = c·u + t` (u unit, t ⊥ u):

- **R — radial-zero:** subtract `c·u` from the output `y = x + Δ` (removes the 1D radial component of the update).
- **S — sphere-lock:** rescale `y` back to radius `r` (clamp the norm, keep direction).
- **A — angular-zero:** subtract `t` (kills the entire tangential update).
- **T — matched tangent:** subtract `c·z` for a seeded Gaussian unit tangent z — **the same displacement magnitude as R**, a pure random-direction control.

Unedited replay vs native forward: KL 5.79e-12 / 3.10e-12 / 5.08e-13, zero flips — the instrument is clean. Trust boundary, honestly: truncated contexts, one endpoint per prompt, in-sample interventions on a fixed subspace, and the 48 permutation tests do not clear a familywise threshold — these are exploratory associations, not confirmatory statistics.

### 2.2 The zone table (mean full-vocabulary forward KL in nats)

| Model zone | radial zero (R) | sphere lock (S) | angular zero (A) | matched tangent (T) | R/T |
|---|---:|---:|---:|---:|---:|
| qwen E | 0.0194701057 | 0.886955709 | 1.40522669 | 0.00530204363 | 3.672 |
| qwen M | 0.00391869436 | 0.00859508887 | 0.1490265 | 0.00437828022 | 0.895 |
| qwen X | 0.0698680826 | 0.0481768571 | 0.48419977 | 0.331369992 | 0.211 |
| smol E | 0.00468769161 | 1.26939444 | 1.31318767 | 0.00242926134 | 1.930 |
| smol M | 0.00285919249 | 0.00413112383 | 0.0393738876 | 0.00358454184 | 0.798 |
| smol X | 0.0263278353 | 0.0183927585 | 0.2550359 | 0.197484427 | 0.133 |
| hone E | 0.00734412979 | 0.00546836403 | 0.104851384 | 0.00318183708 | 2.308 |
| hone M | 0.00133003375 | 0.00531885193 | 0.0706489748 | 0.000344298469 | 3.863 |
| hone X | 0.00142474083 | 0.00083956224 | 0.0849979796 | 0.00249873137 | 0.570 |

E/M/X = first three / interior / last three block calls. This one table contains the whole plot.

### 2.3 Twist 1: Entry Sphere-Lock Catastrophe vs Muon Calm

At entry, clamping the norm (S) is catastrophic for the AdamW models: **Qwen 0.887 nats (11/16 flips at L0 alone: 2.3258), SmolLM2 1.269 nats (14/16 flips at L0: 3.7901)** — nearly as bad as deleting the *entire angular update* (A: 1.405 / 1.313 nats). Yet the 1D radial projection removal (R) at the same layers costs only **0.0195 / 0.0047 nats**: sphere-lock is **45.6× / 270.8× worse than radial-zero**. How can clamping a norm be worse than deleting the radial update entirely? The report's scale lemma gives the intuition: with `y = x + Δ`, `‖y‖² = (r+c)² + ‖t‖²`. **R leaves radius `√(r² + ‖t‖²)`** — even with c = 0 the tangential update still inflates the norm Pythagorean-style. **S preserves the output direction while R generally changes it.** So R deletes one coordinate of a update whose norm growth is mostly carried by the tangential part anyway; S *forbids* the norm from doing whatever the network is using it to do, at the exact layers where entry norm growth is 4–6×. Killing the radius at the gate is like welding the doors of a cathedral shut at the moment the foundation is being poured.

And yet **Hone-Muon shrugs it off: S at entry = 0.00546836403 nats — ~200× calmer** than the AdamW models (162× vs Qwen, 232× vs SmolLM2). Same intervention, opposite universe. The report's Wall-1 why-peel lands on the conditional normalization cancellation: at the final RMSNorm, a pure positive scale edit cancels *exactly* at zero ε (Qwen L23 S = 6.4278e-13, SmolLM2 L31 S = 6.2613e-13, while R peaks at 0.147647 / 0.032414) — radius is a gauge degree of freedom that later normalization can absorb. Whether Hone's looped, Muon-trained, 600-cell architecture exploits this gauge freedom more gracefully, or whether its smaller relative updates (entry relative update 0.53 vs 13.7–20.6 for the HF models) simply never ignite the Pythagorean term, is precisely the W4-A measurement (`‖h_l + Δh_perp‖/‖h_l‖` layer by layer). The intuition to hold: **AdamW entry layers live on a knife-edge of norm ignition; Muon entry layers live in spherical calm.**

### 2.4 Twist 2: The Exit Inversion

Walk to the last three layers and the R/T ratio **inverts**: Qwen X **0.211**, SmolLM2 X **0.133** — a single random tangent direction does **4.74× / 7.50× MORE damage than the radial direction**. (Hone's exit is 0.570 — the inversion is strong in both AdamW models, milder in Hone; we report all three.) The mechanism is visible in the appendix: at the final block, **S cancels to ~1e-13** (final RMSNorm mods out a pure radius edit) while **R peaks at 0.1476 / 0.0324** — because interior skip additions can turn a scale change into a *direction* change that a later scalar restore cannot invert. Meanwhile the exit fans out into vocabulary space, so tangential (direction) errors hit the logits directly. **Entry is radial-dominant (R/T = 3.67 / 1.93 / 2.31); exit is tangent-dominant (0.21 / 0.13 / 0.57).** The asymmetric cathedral of W2-C is now a causal theorem about where direction matters and where radius matters — and it is exactly why the V1 bit-allocation instinct (protect the gates, quantize the nave) had it half right: the gate protections should differ *by kind*, not just by width.

### 2.5 Twist 3: The Mid-Stack Collective Paradox

Delete the radial update at any ONE middle layer: **Qwen 0.0039 nats, SmolLM2 0.0029 nats, Hone 0.0013 nats** — less than a matched random tangent at the same sites (Qwen M T = 0.0044, Smol M T = 0.0036). Individually, the middle's radial wires look like decorative scaffolding. Now delete them **jointly across all middle layers**:

- **Qwen: 0.1534475678 nats, 37.50% argmax flips (6/16)**
- **SmolLM2: 0.8995339587 nats, 25.00% flips (4/16)**
- **Hone: 0.02077721712 nats, 18.75% flips (3/16)** — **43× calmer than SmolLM2**

The joint damage exceeds the sum of the largest individual middle deletions by **2.18× / 12.10× / 2.60×** — KL has no additive composition guarantee; covariance terms, moving directions and feedback all contribute. The middle is **locally tolerant but collectively sensitive**: a distributed constraint satisfaction holding the residual stream's radius budget together, not a pile of independent screws. Note also Hone's mid R/T = **3.863** — every Hone middle call exceeds its matched tangent control in *relative* terms even though absolute KLs are tiny: a low absolute KL can coexist with high relative radial sensitivity. And the radial share of update energy tracks radial-zero damage with Spearman **ρ = 0.6904 (p = 0.001996) for Qwen and ρ = 0.7911 (p = 0.001996) for SmolLM2** — but only **ρ = 0.5035 (p = 0.117764)** for Hone, where radial share instead tracks the *tangent* control (ρ = 0.8042). The predictor that works on one architecture family fails on the other. Honest boundary: these permutations do not clear a familywise threshold over 48 tests — exploratory associations only.

### 2.6 Twist 4: The Bow-Tie Causal Rank Collapse

Compress each tested layer's update Δ to its top-r SVD subspace (keep-only, in-sample, shared batch basis):

- **SmolLM2: `L1, L8, L16` pass at rank 1** (< 0.05 nats KL); `L0` needs **rank 64**; `L31` (exit) **misses through rank 64** — keep-64 still costs 0.0985 nats despite **99.9% of update energy retained**.
- **Qwen: `L1` passes at rank 4, `L12` at rank 16**; `L0`, `L6`, `L18` need **rank 64**; `L23` **misses through 64** (keep-64 = 0.15043 nats with 97.8% energy retained).
- **Hone: `L6, L9` pass at rank 1**; entry `L0/L1/L3` and final `L11` pass at **rank 16**.

The shape is a **bow-tie**: entry and exit demand huge rank (the whitening gate and the vocabulary readout are high-dimensional, full-spectrum operations), while the nave collapses to rank 1 — a single dominant direction per layer carries the behavior. Two honest cautions from the report: rank 1 may simply reflect a *weak* block (no rank-zero baseline establishes necessity), and the fitting basis includes the scored endpoints (in-sample). But the collision is real and important: **spectral energy and behavioral fidelity are different currencies** — 99.9% of the energy can survive while the prediction still breaks.

---

## 3. The Unified Picture: The Puzzle Artwork, Rebuilt

Now pull the pieces together. V1's cathedral — hyperbolic token clouds (δ ≈ 0.014–0.020, 0/103 positive spherical excess) moving by 79–96% angular updates on S^{d−1}, flanked by entry/exit gates, with Inkling-2-Mini's three-regime norm-preserving post-training drift — survives, but W3-A and W3-B add the *motor*, the *asymmetry*, and the *wiring diagram*:

1. **The stage is the hypersphere; the content is a hyperbolic tree.** (Unchanged from V1: tangent-space flatness vs cloud-level CAT(0)-ish geometry — two different objects, no contradiction.)
2. **The motor is a tug-of-war, not a rotation engine.** Mid-stack OV products are **57.6–59.2% symmetric** copy-like operators, and the angular, norm-preserving motion emerges from **Attention and MLP antagonism** (cos −0.14…−0.24, radial corr −0.17…−0.45) — a dynamic homeostasis that instruction tuning *tightens*. The cathedral's rotations are emergent dynamics, not written Lie generators.
3. **The gates are asymmetric *in kind*, not just in width.** Entry is **radial-dominant** (R/T = 3.67 / 1.93 / 2.31): the first thing a network does is pour norm into the stream (4–6× growth), and forbidding that (sphere-lock) is catastrophic for AdamW models — **unless** you are Hone-Muon, where the same clamp costs 0.0055 nats. Exit is **tangent-dominant** (R/T = 0.21 / 0.13): final RMSNorm mods out radius, and direction errors fan out into vocabulary space. The two-gate cathedral is really a **radial gate at entry and a directional gate at exit**.
4. **The nave is a distributed radial budget.** Individual radial deletions are invisible (< 0.004 nats); joint deletion collapses predictions (0.153–0.900 nats, 25–37.5% flips). Radius is carried collectively, layer by layer — which suggests an architecture that **carries radius alongside direction explicitly** (the report's Conjecture A: unit-vector stream + per-token log-radius scalar, an invertible reparameterization `x = e^s·u`).
5. **The bow-tie rank law.** Entry/exit need rank 16–64+ (and exits miss even at 64); the nave compresses to rank 1. Compression budget should follow *downstream behavioral error*, not spectral energy.
6. **Three-regime post-training (Inkling-2-Mini, from V1/W2B)** fits on top: norm-preserving angular drift (norm ratios 1.007–1.011, angles 43.4° → 32.6°) with monotonically rising expert specialization Gini 0.052 → 0.140 — SFT rotates weights on the sphere of constant norm while the homeostat tightens (W3-A) and the gates erode (V1's drift-concentration result, ρ = 0.7071).

**What this feeds back into architecture design.** The W3-B report's three conjectures to test: (A) carry radius alongside direction as an explicit per-token scalar stream; (B) place metric gates by *rescue* experiments rather than a fixed first/last schedule — protect the first block's radius in AdamW models, permit adaptive interior refresh, and test separate gates before each Hone loop; (C) budget rank by held-out downstream error, keeping dense exits until a held-out basis clears both KL and flip thresholds. Each has an explicit kill gate. A frozen-model edit cannot establish retrained architecture quality — that needs training runs.

---

## 4. Open Questions & What W4-A Is Testing Next

The W4-A master peel (SOP-25 × SOP-27, CPU-only) targets exactly the causal gaps W3-A/W3-B left open, with a new controlled-null probe (`probe_w4a_homeostasis_nulls.py`) on Qwen2.5-0.5B, SmolLM2-360M and Hone:

1. **Learned arrangement vs algebraic artifact.** Compare trained OV skew and Attn/MLP anti-alignment against (i) freshly randomly initialized same-architecture blocks (pre-RMSNorm intact) and (ii) row/column-permuted weights on the *exact same activations*. Is the tug-of-war learned, or does pre-RMSNorm algebra manufacture it for free?
2. **Why is `W_O W_V` 58–59% symmetric?** Measure its spectral signature — trace, top real vs imaginary eigenvalue ratio, `cos(v, W_O W_V v)` — to test whether the symmetry comes from induction/suppression-style diagonal copying or low-rank rank-1 symmetric outer products.
3. **Pythagorean norm ignition, measured.** Layer-by-layer `‖h_l‖`, `‖h_l + Δh_perp‖/‖h_l‖`, `‖Δh_l‖/‖h_l‖` across all three models, to prove algebraically and numerically why sphere-lock is 45×–270× worse than radial-zero at entry in AdamW yet ~200× calmer in Hone-Muon.
4. **The hyperbolic tree, proven properly** (carried from V1): Euclidean clouds matched for spectrum/norms/clusters vs real token clouds — is δ ≈ 0.014–0.020 genuinely CAT(0)-ish or just concentration?
5. **Rank of behavioral sections after family effects** (carried from V1): leave-template-out splits; does the bow-tie's rank-1 nave survive family-controlled testing, and does it scale with model size?

Plus the standing caveats: W3-A's Poisson p-values are uncalibrated; W3-B's permutation tests are exploratory (no familywise clearance); quantization effects on the homeostasis are **not measured** anywhere yet; and Hone is excluded from W3-A's Cartan probe (fused blocks, packed linears).

---

## 5. Live Update: Muse Glimmer 1.5 Flagship on H200

The braided Moissanite-Labs + Dyadic-Cathedral build is **live on H200 right now** (`ahrazzle/6b280f251ba84414f287d486`; one H200 at $5/hour, ≤ 90 min, $7.50 compute cap). Branch `feat/dyadic-pcwsc-schur-cathedral` at commit `3b824ddf4a2fbe337f473e3249075c9971e340b6`. The ledger:

- **Braided advances:** normalized `PC-WSC` (group covariance `(H + 0.15·mean(diag H)·I)/1.15`), **batched dyadic Schur search** (28 candidates, four at a time, first ties preserved), `DRQ`-inspired iterative BF16 scale refit (recompute Schur codes at 100/95/90/85/80% of peak, accept only strict decoded-loss reductions), and **5-bit Cathedral protection at language layers 0/1/2/50/51** (layer 2 added vs V1, following the entry-sensitivity studies' T1/T2 peaks).
- **Measured gains (synthetic 64×128 weights, 512 calibration / 512 held rows, seed 20261220):** error **1.43276036 → 1.25517762 (−12.39%)**, KL **0.01025809 → 0.00890591 (−13.18%)**. Dyadic pre-pack drift **0.0**. Controls: PC error 8.45595741, SQ and searched-SQ both 1.37535739 — the refined dyadic wins.
- **Walsh-128 cleanly falsified and dropped:** rotated drift 0.01505494 (vs dyadic 0.0), error 1.55623615, KL 0.01124570 — worse than the unrotated dyadic arm. The BF16 rotation breaks exactness here; the A16 lattice codec stays skipped.
- **Payload:** custom `siliglimmer-cathedral-v1` sharded safetensors, **4.49267683 raw bpw** (16,722,095,104 bytes / 29,776,626,688 parameters), group size 64, BF16 scales, packed dyadic exponents; norms/KV/biases stay BF16.
- **Verification:** 60/60 test executions across R4 modes A/B/C, three byte-identical probe outputs (SHA-256 `12e560f2…`), zero bare asserts, hygiene clean (WEIGHTS=0). CPU smoke reload matched parameter hashes and generated from text and image (wiring only).
- **H200 gates:** exact cold-reload hashes, strict wins over PC/SQ/searched-SQ on every target matrix, 16,384 held tokens with forward KL in [−1e-6, 0.07], 12/12 exact OCR, NVML telemetry ≥ 95 Hz. Staging target `ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral-staging` (private, after full-model gates).

The Cathedral bit-allocation instinct from V1 is now **causally informed** by W3-B: 5-bit at the radial-critical entry gates (0/1/2) and the directional-critical exit (50/51), 4-bit in the rank-1-compressible nave. The quantization engine and the surgery instrument are telling the same story from opposite directions.

---

## 6. The Honest Ledger: What Died, What Survives, What Is Still Open

- **Died:** `H_Lie` (skew-dominant OV rotations) — 0/4; strict `H_Geometry` (pure concentration story) — 0/4; "two universal κ > 10 gates" (V1/W2-C); "rank ≤ 8 behavioral sections" at token level (0/103); Walsh-128 for this wire format (drift 0.0151, worse error); any universal privileged exit axis (Qwen L0 R/T = 0.49 breaks it).
- **Survives, bounded:** the asymmetric entry-dominant cathedral (now causal: radial-entry / tangent-exit); Attn–MLP antagonistic homeostasis (correlational — causation untested); hyperbolic token clouds (screening flag, δ ≈ 0.014–0.020); bow-tie rank collapse (in-sample); NeDO chirality invariance 0/54 (instrument proven); the dyadic-gauge + Schur quantization engine (drift exactly 0).
- **Still open:** the *cause* of angularity (RMSNorm/concentration/cancellation interventions — W4-A); matched quantization vs homeostasis (never measured); calibrated involution p-values; family-controlled behavioral rank; retrained (not frozen-edit) validation of the three Cathedral design conjectures.

---

*End of writeup. All numbers trace to `RECEIPT_T1/T2/T3/T4/W2B/W2C/W3A/W3B/GLIMMER_BRAID.md` and the corresponding `REPORT_*.md` files in `scratch/lpi206_ml_campaign/`; the master why-peel is `PROMPT_W4A_SOP27_MASTER_PEEL.md` (`scratch/portals/ml_wave_dec20/SOP27_WHY_PEEL_ML_WAVE_DEC20.md`). V1: `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V1.md`.*
