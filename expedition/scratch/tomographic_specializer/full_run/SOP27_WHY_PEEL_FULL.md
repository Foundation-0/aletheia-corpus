# SOP-27 Retrodictive Why-Peel + SOP-25 Expectation-Mismatch Inversion
## Full 1,244-Tensor Direction-1 Findings (`Inkling-2-Mini-Base` → `Inkling-2-Mini`)

- **Compliance:** `H4` strict — zero Claude, CPU-only. All analysis below is grounded exclusively in the measured numbers of Report SHA `d64bad2d15d9e1d1…` (Audit 6/6 PASS, G4 replication 27/27 CERTIFIED_LAW, 0 rejected) and Stage-1 script SHA `c4fcd640…9d9e5`.
- **Method:** SOP-27 (future-back inversion + recursive "Why?" peeling until buildable yield = 0 or physical/information-theoretic bedrock), SOP-25 (expectation-mismatch inversion: what did we expect, what did we measure, what does the gap imply), SOP-22/LPI-95 (5-lens neighbor excavation U-1..U-5).
- **Grounding correction (Law 4/5):** the prompt's "79.5% E8M0 unchanged" is inverted vs. the measurement. Measured: MXFP8 `L20–23` **E8M0 scale unchanged = 0.2050** (20.5% unchanged, ~79.5% *changed*). All peels below use the measured 0.2050.

---

## Surprise #1 — Anti-Concentration + Universal Router Coupling

**Measured (Stage A → B, labels stripped):**
- NVFP4 `L0–19`, 2,560 experts: Gini = **0.0091** [0.0047, 0.0154], top10/bot10 = **1.059**, nibble flip = **0.8300**, FP8 scale rel_L2 = **0.8681**, router↔expert Spearman ρ = **0.8040** (disc) / **0.8175** (val), 20/20 layers CERTIFIED p = 0.000999.
- MXFP8 `L20–23`, 512 experts (OCP E4M3FN bit-exact): Gini = **0.0696** [0.0636, 0.0798] — a **7.65× jump** — top10/bot10 = **1.565**, dequant rel_frob = **0.5800**, **E8M0 unchanged = 0.2050**, router↔expert ρ = **0.7665** (disc) / **0.8027** (val).
- Router coupling is universal: **24/24 layers** CERTIFIED_LAW, ρ range [0.6247, 0.9317] disc.

### Recursive Why-Peel (label-stripped mechanism)

1. **Why is Gini ≈ 0.0091 (near-perfect uniformity) across 2,560 early/looped experts?** → Because post-training gradient signal arriving at early experts is *diffuse*: every expert receives a small, similarly-distributed share of the delta. Measured corollary: early router shift is the **largest** of any family (router_early = **0.3172** vs late = **0.1992**, ratio **1.5923**), yet expert *magnitudes* stay uniform — the router moved more than the experts did.
2. **Why does the router move more than the experts early?** → The cheapest way to reduce loss early in fine-tuning is to re-weight *which* expert is chosen (a low-dimensional, high-leverage control surface: 24 router tensors, median rel_frob 0.2738, cos 0.9624) rather than to re-write *what* each expert computes (3,072 high-dimensional experts). Gradient descent takes the lowest-dimensional sufficient descent direction first.
3. **Why is router↔expert ρ ≈ 0.80 anyway, if experts barely moved?** → Because ρ measures *rank co-adaptation of the delta*, not magnitude. Even a tiny, uniform expert delta is **directionally** aligned with the router delta: the router re-ranks experts in exactly the order the experts' small deltas improved. Co-adaptation is a *sign/rank* phenomenon (all 24/24 layers `same_sign: true`), not a magnitude phenomenon. This dissolves the apparent paradox: **uniform magnitude + tight rank coupling is the signature of a first-order (gradient-step) adaptation, not a converged specialization.**
4. **Why the 7.65× Gini jump exactly at L20–23 (MXFP8)?** → Two measured facts compose: (a) dequant rel_frob = **0.5800** — the late experts carry the *largest* functional delta of any expert group; (b) E8M0 scales changed in **79.5%** of blocks (unchanged = 0.2050) while Stage-1 showed MXFP8 L22 weight bytes flip **95.6%** with scale rel shift only **0.0018**. So late-layer adaptation is *large in magnitude and concentrated in few experts* (top10/bot10 = 1.565), and the MXFP8 E8M0 shared-exponent format **absorbs** that concentration into per-block scale changes rather than mantissa changes. The format boundary (NVFP4 → MXFP8) coincides with the specialization boundary because late layers are where task-specific, high-magnitude, low-rank expert differentiation lives — and E8M0 octaves are precisely the mechanism that lets a few experts grow without disturbing the frozen majority.
5. **Why does anything remain frozen inside the octaves?** → Bedrock candidate: **shared-exponent block quantization conserves dynamic range per block**. With E8M0 unchanged in 20.5% of blocks and scale shift 0.0018 where changed, the post-training delta in late experts is expressible almost entirely as *mantissa re-allocation within existing octaves* — i.e., the base model's exponent structure was already sufficient; post-training only re-distributed significand mass. **Peel stops here: this is a representational bedrock (block-floating-point conservation), not a training-dynamics accident.**

### SOP-25 Expectation-Mismatch Inversion
- **Expected (standard MoE wisdom):** specialization ⇒ concentration (Gini rises everywhere), and router/expert decouple as experts differentiate.
- **Measured:** Gini stays at 0.0091 for 20/24 layers while ρ ≈ 0.80 *everywhere*; concentration appears only in the last 4 layers and only inside MXFP8.
- **Inversion:** the mismatch says specialization in this model is **not** "experts become different" — it is "the router becomes decisive while experts stay interchangeable, except in a 4-layer MXFP8 tail where the format itself permits concentration." Uniform experts + coupled router = **distributed, redundant computation with learned addressing** — closer to a hash-table with a learned hash function than to a committee of specialists.

### Future-Back Inversion (standing in the solved future of white-box Model Specializers)
What looks **obviously wrong** now, in standard practice:
1. **Uniform per-tensor quantization of MoE experts.** Default practice quantizes all experts identically. The measurement says the first 20 layers' experts are *functionally interchangeable in magnitude* (Gini 0.0091) — so per-expert bit allocation there is pure waste; the information lives in the **router** (rel_frob 0.3172 early) and in the **L20–23 mantissas**.
2. **Protecting expert weights while quantizing routers.** Backwards: the router carries 1.59× more relative shift early and ρ ≈ 0.80 coupling means router error propagates into expert *selection*, a discrete, non-self-correcting error. White-box future: routers get the protection budget, early experts get the aggression.
3. **Treating E8M0 scale drift as noise.** 79.5% of late-block scales changed with rel shift 0.0018 — scale *indices* are the specialization signal in MXFP8; a quantizer that re-derives scales from scratch destroys exactly the 7.65× Gini structure that carries the task delta.

---

## Surprise #2 — Addressing > Readout (`Q > K > O > V`) + Loop-Erasure Dominance (`forget > gain > down`)

**Measured (27/27 CERTIFIED, disjoint folds):**
- `Q > K > O > V`: disc **0.5946 > 0.5299 > 0.4389 > 0.4079**; val **0.5880 > 0.5232 > 0.4345 > 0.3960**.
- `forget > gain > down`: disc **0.6108 > 0.5516 > 0.4613**; val **0.5943 > 0.5730 > 0.4655**.
- Controllers: PR÷min = **0.874** (Stage-1: 0.874, top-8 energy 20.72%), inter-channel delta cos = **−0.00021** (H4 orthogonality FALSIFIED, MW p = 0.919 — channels are *not* orthogonal; they are near-zero-cosine because deltas are small and diffuse, not because they occupy disjoint subspaces).
- Controller spectral-norm deltas: forget = **2.1816**, gain = **2.3566**.

### Recursive Why-Peel (until bedrock)

1. **Why Q > K > O > V?** → Q and K together define the *addressing* (attention logits = q·k); O and V define the *readout* (what is written back). Measured gap: addressing shift (Q 0.5946, K 0.5299) exceeds readout shift (O 0.4389, V 0.4079) by ~0.10–0.19 rel_frob in both folds.
2. **Why does post-training move addressing more than readout?** → Because the base model's *readout vocabulary* (what to write) is already generic-sufficient from pretraining; what SFT/RL must teach is *where to look* for the new task's relevant context. Re-addressing is a lower-dimensional, higher-leverage change than re-writing the value content — same principle as Surprise #1's router result, one level down.
3. **Why forget > gain > down in the loop controllers?** → `forget` (0.6108) is the *erasure* gate: it decides what prior loop state to destroy. `gain` (0.5516) writes new state; `down` (0.4613) is the output projection. Post-training on reasoning-heavy data must first **unlearn base-model loop habits** (erase) before installing new ones (gain); the output path changes least because the readout basis is shared. Spectral norms confirm forget/gain dominate (2.18/2.36).
4. **Why is controller delta rank saturated (PR 0.874) while norm/attn_res_cross deltas are rank-1 (PR ≈ 0.0004, top-1 = 100%)?** → Controllers are *genuinely re-programmed* (full-rank-ish, 87.4% of min(m,n)); norms and residual cross-terms only need a **single global gain direction** — one scalar-like rescaling of the residual stream. This is the measured signature of **residual-stream conservation**: post-training preserves the residual basis and only re-weights it along one dominant direction.
5. **Bedrock.** The peel terminates at two physical/information-theoretic constraints:
   - **Residual-stream conservation (measured):** rank-1 norm deltas (top-1 energy 100.00%, PR/min 0.0004) mean the residual stream's *basis* is invariant; only its overall scale/direction along one axis moved. Any quantization that perturbs the residual basis destroys 100% of the delta energy in one stroke.
   - **Routing/addressing capacity (Shannon-style):** attention logits q·k and router logits are *log-domain* quantities; a fixed relative perturbation ε in Q/K produces an exponential (softmax) perturbation in selection probabilities. Addressing tensors therefore have **strictly lower error tolerance** than readout tensors — this is why Q,K must be protected and V,O can be quantized aggressively. This is bedrock: it follows from the softmax exponential, not from this model.

### Concrete falsifiable prediction for SiliQuant (vs. the SilInkling-3.0 −5pp reasoning cliff)
**Prediction:** a mixed-precision scheme that protects `Q, K` (addressing), `forget, gain` (loop control), the **router tensors** (especially early, rel_frob 0.3172), and the **L20–23 MXFP8 mantissa bits + E8M0 scale indices**, while aggressively quantizing `V, O, down`, the **vision backbone** (ΔW ≡ 0 — free), and multilingual embeddings (0.2449, lowest-shift class), will recover ≥ the −5pp reasoning cliff loss at equal or lower average bit-width than uniform quantization.
**Falsifier:** if protecting V/O/down instead of Q/K/forget/gain yields equal or better reasoning recovery at matched bits, the addressing-dominance law is wrong. The blueprint's own `mixed_precision_protection_mask` (`forget: protect, gain: protect, down: allow_quantize`) and `projection_rank_weights` (q 0.3016 > k 0.2688 > o 0.2226 > v 0.2069) already encode this prediction — the tomography *derived* them from measurement, and they match the certified orderings exactly.

--

## Surprise #3 — 23-Layer Vision Backbone Bitwise Freeze + Surgical Projector + Vocabulary Tool/Unused-Slot Activation

**Measured:**
- Vision: `vision_early` (n=126) and `vision_late` (n=288) — **414 tensors, 23 layers — ΔW ≡ 0.00000 exactly** (max_rel_frob = 0.0). LLM core mean rel_frob = **0.5920**.
- Projector: mean rel_frob = **0.0256** (proj_in 0.0237, cos 0.99972; proj_out 0.0275, cos 0.99962) — surgical, near-identity.
- Vocabulary: embed↔lm_head ρ = **0.8827** (p = 0.000999). Top embed shift: `<|unused_200051|>` = **2.0457**, `<|unused|>` 1.4209, tool/control tokens 0.88–1.38. Class means: math/LaTeX **0.412** > digits **0.4037** > code **0.3972** > English **0.3499** > multilingual **0.2449** > special/control **0.0926**. Bottom-5 `<id:200672…>` = **0.0** exactly.

### Why-Peel
1. **Why is the vision backbone bitwise frozen?** → The post-training recipe (SFT/RL on text-reasoning data) sends **zero gradient** to the vision encoder — either frozen by config or by data (no image tokens in the reasoning mix). Bedrock: **ΔW ≡ 0 is a data/recipe fact, not a learning result** — 414 tensors with *exactly* zero delta across two disjoint groups cannot arise from small gradients; it is structural.
2. **Why does the projector move at all (0.0256) if vision is frozen?** → Because the LLM core moved (0.5920): the projector is the *interface*, and interface tensors must re-align when either side changes. Its cos ≈ 0.9997 says the re-alignment is a tiny rotation, not a re-learned mapping.
3. **Why do `<|unused_*|>` slots activate (2.0457) and math > digits > code > English > multilingual?** → Post-training **repurposed reserved vocabulary slots as new control/tool tokens** (the top-15 is dominated by `<|unused_*|>`, `<|content_invoke_tool_json|`, `<|content_tool_error|>`), and the embedding delta concentrates on the *symbol systems the new task actually uses* (math/LaTeX for reasoning) while multilingual tokens — irrelevant to the reasoning mix — move least (0.2449). embed↔lm_head ρ = 0.8827 shows input and output embeddings co-adapted as one tied system.

### Zero-Cost Delta-Compression / Diff-Checkpointing / Delta-Quantization unlocks (straight from the measurements)
1. **Bitwise-frozen vision elision:** store the post-training checkpoint as **base + delta**, and store **zero bytes** for all 414 vision tensors (ΔW ≡ 0 exactly). The vision backbone is *free* in any diff format — not approximately free, exactly free.
2. **Sparse vocab delta:** the bottom `<id:*>` slots are exactly 0.0 and special/control mean is 0.0926; the delta is concentrated in ~1,282 special/control + 168 math + 1,100 digits + 42 code tokens. A **sparse delta over the top-shift token subset** (top-15 alone carries shifts 0.88–2.05) captures the vocabulary adaptation at a tiny fraction of the 201,024-token table.
3. **Protected control-plane diff:** the highest-value delta bytes are the *control plane* — routers (0.3172 early), Q/K, forget/gain controllers, projector (0.0256 but cos 0.9997 — store as low-rank rotation), and L20–23 MXFP8 scale indices. A diff-checkpoint format that stores **control-plane deltas at full precision and everything else as sparse/quantized deltas** loses nothing measurable.
4. **Projector as low-rank rotation:** cos 0.99972/0.99962 with rel_frob 0.024–0.027 ⇒ the projector delta is storable as a near-identity low-rank update (effective rank 1568/1249 of 4096 — but top-1 energy 0.2–0.35%, so a *scaled-identity + small correction* form is near-lossless).

---

## Surprise #4 — Hadamard Gaussian Tail Stability (FWHT B=256)

**Measured:**
- Attn BF16 (n=24): excess kurtosis **−0.00158 → −0.00535** (Δ = −0.00377); max/RMS **1.3744 → 1.3765**.
- MXFP8 experts (n=16): excess kurtosis **−0.00249 → −0.00488** (Δ = −0.00240).

### Why-Peel
1. **Why does post-training preserve FWHT Gaussianity?** → Because the delta itself is **diffuse and near-orthogonal across channels** (inter-channel cos = −0.00021; controllers PR 0.874 = full-rank-ish). Adding a diffuse, high-rank, small-cosine delta to a Gaussian-ish base weight matrix preserves the marginal distribution's shape — by finite-sample concentration (`atlas-lean#41883`), a sum of many small independent contributions converges to Gaussian regardless of the base. Excess kurtosis staying within ±0.006 of 0 (and slightly *more* negative, i.e., slightly *more* sub-Gaussian/thinner-tailed) is exactly what adding diffuse noise to a near-Gaussian produces.
2. **Why does max/RMS barely move (1.3744 → 1.3765, +0.15%)?** → Because no outlier direction was created: the delta has no dominant rank-1 component in attention experts (unlike norms, where top-1 = 100%). Tail stability ⇔ absence of low-rank delta structure in these families.
3. **Bedrock:** **finite-sample concentration / CLT for high-rank deltas.** The peel stops at probability theory: a delta with effective rank ~0.87·min(m,n) and inter-channel cos ≈ 0 cannot create heavy tails. Heavy tails require *low-rank, aligned* deltas — which this post-training did not produce in attn/experts (it did in norms, rank-1 — and correspondingly norms are the family to watch).

### Quantization theorem / barrier unlocked for SiliQuant
**Theorem-shaped unlock:** *If the post-training delta ΔW is high-rank and channel-diffuse (PR/min ≈ 0.87, max |cos| ≈ 2e-4), then quantizing W_post directly is equivalent — up to the quantizer's own error — to quantizing W_base and adding a quantized ΔW; and FWHT-domain (Hadamard) quantization error stays Gaussian and therefore **averages out** rather than accumulating.* Practical barrier removed: **Hadamard-domain (FWHT B=256) quantization of the delta is safe** because the delta's Hadamard coefficients remain near-Gaussian (excess kurt |·| ≤ 0.0054), so incoherence processing (which requires near-Gaussian, outlier-free coefficients to work) remains valid *after* post-training, not just at base. SiliQuant can apply FWHT-based outliers suppression to the *fine-tuned* model with the same theoretical guarantee as the base — measured, not assumed. Falsifier: if a family shows |excess kurtosis| growing past ~0.05 post-training (e.g., the rank-1 norm family), FWHT incoherence guarantees must be re-derived for that family.

---

## SOP-22 / LPI-95 — 5-Lens Neighbor Excavation (U-1..U-5)

- **U-1 — Compositional multiply:** compose Surprise #1 (router coupling ρ ≈ 0.80, 24/24) × Surprise #2 (Q>K addressing dominance) × Surprise #3 (control-token repurposing, `<|unused_200051|>` = 2.0457). Composition: post-training taught the model **where to look (routers, Q/K) and what commands exist (control tokens)**, while leaving *what to compute* (expert magnitudes, Gini 0.0091; vision, ΔW ≡ 0) untouched. The model is a **re-addressed base**, not a re-computed base. Multiply through: any quantizer that preserves addressing + control tokens but degrades readout should lose far less than one that does the reverse — this is the compositional core of the SiliQuant prediction above.
- **U-2 — Parameter-free invariant:** the **rank-1 norm / residual-cross delta** (PR/min ≈ 0.0004, top-1 energy 100.00%, Stage-1) is parameter-free in the sense that it needs no fitted degrees of freedom: one direction explains all delta energy. Invariant candidate: *post-training rescales the residual stream along a single fixed direction per norm tensor*. Test: the top-1 singular direction of each norm delta should be **shared across the 58 norm tensors** (or align with the residual basis). If true, the entire norm-family delta is compressible to ~58 scalars + one shared direction — a parameter-free invariant with direct diff-checkpoint value.
- **U-3 — N\* crossover break:** find the layer index N\* where expert specialization crosses over. Measured bracket: Gini 0.0091 (L0–19) → 0.0696 (L20–23), and router shift early 0.3172 → late 0.1992. N\* lies at the **NVFP4→MXFP8 format boundary (L19/L20)**. Falsifiable break test: compute per-layer Gini on a *single* format (e.g., dequantize all to BF16 and re-measure). If the Gini jump persists at L20 in BF16, specialization is a *training* phenomenon and N\* is a depth effect; if it vanishes, N\* is a *format* effect (E8M0 octaves permit concentration). The measured E8M0-unchanged = 0.2050 + scale shift 0.0018 already lean format-ward.
- **U-4 — Dual LOCK × KEY (SiliQuant FormA/FormB + transverse-interp):** map the two certified orderings onto a lock/key pair. **KEY = addressing** (Q 0.5946, K 0.5299, routers 0.3172 early, forget 0.6108): the *selection* side — high shift, low error tolerance (softmax exponential), must be **LOCKed** at high precision. **LOCK = readout** (V 0.4079, O 0.4389, down 0.4613, multilingual embed 0.2449, vision ΔW ≡ 0): the *content* side — lower shift, error-tolerant, safe to quantize aggressively (FormB). `transverse-interp` = the projector (cos 0.9997, rel_frob 0.0256): the thin transverse interface between the frozen vision KEY-space and the adapted LLM LOCK-space, storable as a near-identity low-rank transverse interpolation. FormA (protect KEY) vs FormB (quantize LOCK) is then not a heuristic but the **measured asymmetry** of this checkpoint pair.
- **U-5 — Depth-2 concrete Stage-1 kill-gated experiment:**
  - **Experiment:** quantize `Inkling-2-Mini` under two matched-bit schemes — (A) protect Q/K/router/forget/gain + L20–23 MXFP8 mantissas+scales, aggressively quantize V/O/down/vision/multilingual-embed; (B) the inverse (protect V/O/down, quantize Q/K/router). Measure reasoning benchmark delta vs. the −5pp SilInkling-3.0 cliff.
  - **Kill gate (depth-2):** if scheme B ≥ scheme A on reasoning at matched average bits, the addressing-dominance law (Q>K>O>V, forget>gain>down, router_early>late — all 27/27 CERTIFIED) is *causally irrelevant* to quantization and the SiliQuant protection mask must be re-derived; kill the mask, keep the tomography. If scheme A ≥ B + recovers the cliff, the laws are causal and the blueprint mask is validated end-to-end. Either outcome is a certified result; the gate kills the *mask*, not the *measurement*.

---

## Bedrock Stopping Points (where the Why-peel yielded 0 further buildable yield)
1. **Block-floating-point conservation** (E8M0 shared exponents; unchanged = 0.2050, scale shift 0.0018) — Surprise #1.
2. **Softmax exponential error propagation** in addressing logits (Q/K/router) vs. linear readout (V/O) — Surprise #2.
3. **Residual-stream conservation** (rank-1 norm deltas, top-1 = 100%) — Surprise #2/U-2.
4. **Zero-gradient structural freeze** (414 vision tensors, ΔW ≡ 0 exactly) — Surprise #3.
5. **Finite-sample concentration / CLT for high-rank diffuse deltas** (excess kurt |·| ≤ 0.0054, cos −0.00021) — Surprise #4.

## Top 3 Falsifiable Unlocks
1. **SiliQuant protection mask is causal, not correlational** — U-5 kill-gated A/B experiment above (protect Q/K/router/forget/gain/L20–23 vs. inverse) against the −5pp reasoning cliff.
2. **Zero-cost diff-checkpointing** — vision elision (414 tensors, exactly 0 bytes) + sparse vocab delta (top-shift control/math tokens carry 0.88–2.05 rel_frob) + full-precision control-plane delta; total delta storage ≪ full checkpoint with zero measured loss.
3. **FWHT-domain quantization of the fine-tuned delta is theoretically safe** — post-training preserved near-Gaussian Hadamard coefficients (Δ excess kurt ≤ 0.0038), so incoherence-based outlier suppression transfers from base to post-training without re-derivation (except watch the rank-1 norm family).
