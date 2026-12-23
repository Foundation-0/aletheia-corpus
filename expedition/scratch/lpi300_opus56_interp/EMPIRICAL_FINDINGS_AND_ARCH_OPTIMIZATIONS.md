# LPI-300 · Empirical findings and architecture optimizations

Everything here comes from saved JSON. No model was loaded for this write-up. Concepts are defined in `NOVEL_INTERP_CONCEPTS.md`.

**How to read the numbers**
- **Sample:** 8 short English prompts per model (4 fit, 4 test), each also run with its tokens scrambled. This is small. Treat the results as leads, not population estimates.
- **Layer values:** median over tokens (first token dropped), then mean over the 8 natural prompts. "Median" in a table means the median over layers.
- **Single-layer KL:** 2 test prompts, with the first token's state kept intact.
- **Joint KL:** 4 test prompts, with the first token **not** protected. Single and joint KL are therefore not directly comparable.
- **Marked "post hoc":** noticed after seeing the results. It needs a fresh test.

---

## Section A — Cross-architecture findings

### A0. Models covered

| Model | Type | Layers / heads / KV groups / width | Wall s | Peak RSS GiB |
|---|---|---|---|---|
| SmolLM2-360M | causal | 32 / 15 / 5 / 960 | 75.3 | 2.79 |
| Qwen2.5-0.5B | causal | 24 / 14 / 2 / 896 | 85.9 | 3.93 |
| Qwen3-0.6B-diffusion-bd3lm-v0.1 | bidirectional diffusion | 28 / 16 / 8 / 1024 | 149.3 | 5.46 |
| multilingual-e5-small | post-norm encoder | 12 / 12 / none / 384 | 11.5 | ≤5.46 (process high-water mark, inherited) |

Manual replay matched the model's own forward pass exactly (relative error 0.0) in all four. Sampled weight digests were unchanged.

**No Qwen2.5-1.5B data exists.** Base and Instruct were configured, and the log shows weights loading for one more model, but the run ended before saving a result.

### A1. Order exchange: does it matter that attention writes before the MLP?

| Median over layers | SmolLM2 | Qwen2.5 | Qwen3-diffusion | e5-small |
|---|---|---|---|---|
| Swap error (`bracket`) | 0.441 | 0.573 | 0.491 | 1.50 |
| Parallel-block error | 0.391 | 0.500 | 0.380 | 1.40 |
| Lowest parallel error (layer) | 0.070 (31) | 0.083 (22) | 0.203 (24) | 0.719 (11) |
| MLP reaction, real ÷ **random** write | 1.32 | 1.35 | 1.07 | 1.18 |
| Layers where that ratio is above 1 | 29/32 | 24/24 | 18/28 | 12/12 |
| MLP reaction, real ÷ **another token's** write | 0.998 | 1.00 | 1.00 | 1.03 |
| Swap error, scrambled tokens | 0.436 | 0.560 | 0.489 | 1.51 |

- **Order matters.** Running the two sublayers in parallel misses a typical 38–50% of the block's displacement in the three pre-norm models.
- **The MLP's extra sensitivity is not about the token.** It reacts more to a real attention write than to random noise of equal size, but no more than to another token's write. The real writes seem to share directions the MLP is tuned to.
- **Scrambling barely changes it.** At this resolution, order dependence looks like a property of the layer, not of the sentence.

**Does the score predict damage?** Spearman correlation between parallel-block error and the measured single-layer damage:

| | SmolLM2 | Qwen2.5 | Qwen3-diffusion | e5-small |
|---|---|---|---|---|
| All layers | 0.652 | 0.671 | 0.795 | −0.322 |
| Without layer 0 | 0.617 | 0.631 | 0.772 | −0.618 |
| Without layer 0, controlling for depth | 0.627 | 0.587 | 0.399 | 0.462 |

The score carries information beyond depth in the two causal models. In the diffusion model, much of the raw correlation is depth. The encoder's sign flips once depth is controlled, with only 11 layers and a different metric (1−cosine), so it settles nothing.

### A2. Tangent light cone: who feels a change in one token?

| Median over layers | SmolLM2 | Qwen2.5 | Qwen3-diffusion | e5-small |
|---|---|---|---|---|
| Share of energy reaching other tokens, content tangent | 0.023 | 0.025 | 0.065 | **0.465** |
| Same, random tangent (null) | 0.030 | 0.041 | 0.121 | 0.071 |
| Flow arrow, log2(forward ÷ backward) | infinite | infinite | 0.54 (−3.09 to 2.49) | 0.53 (−0.97 to 2.13) |
| Flow arrow, random tangent | infinite | infinite | 0.37 (−1.96 to 2.54) | 0.08 (−1.24 to 0.90) |

- Backward flux in the causal models is exactly zero. The stored arrow of about 65 is a numerical floor, not a measurement.
- In all three decoders, token content spreads **less** than random noise does. In the encoder it spreads about 6.6 times **more**.
- The diffusion model leans forward on median, but its direction changes by layer: layer 1 is +2.5 and layer 16 is −3.1. The random tangent reaches its minimum at the same layer 16, so the arrow is largely an attention-pattern property, not a content effect.

### A3. Write–erase ledger: what survives to the end?

Survival: 1 = persists, 0 = erased, below 0 = reversed. The null uses other tokens' later writes.

| Median over layers | SmolLM2 | Qwen2.5 | Qwen3-diffusion | e5-small |
|---|---|---|---|---|
| Attention survival / null | 0.71 / 0.73 | 0.45 / 0.55 | 3.14 / 3.21 | **−0.40 / 0.39** |
| MLP survival / null | 3.08 / 3.35 | 1.03 / 1.27 | 1.45 / 1.39 | 1.37 / 1.19 |
| MLP survival / null, top 8 dimensions removed | 1.03 / 1.10 | 0.75 / 0.97 | 1.13 / 0.91 | 1.35 / 1.14 |
| MLP writes below their null | 18/32 | **21/24** | 3/28 | 0/12 |
| Final-state energy in the top 8 dimensions* | 0.695 | 0.516 | 0.337 | 0.374 |

*Energy is averaged over the running states, not only the last one.

- **SmolLM2 erasure is mostly generic.** Real and null values nearly match.
- **Qwen2.5 has a token-specific part.** 21 of 24 MLP writes fall below their null, and this holds with the top 8 dimensions removed.
- **The encoder's strong reversal is confounded.** In a post-norm block, the "attention write" includes LayerNorm shrinking the token's own state. That alone can produce negative own-token survival. Do not read it as erasure heads.

### A4. Static writes: how much of a layer is a constant?

| | SmolLM2 | Qwen2.5 | Qwen3-diffusion | e5-small |
|---|---|---|---|---|
| Held-out energy explained, all writes pooled | 0.599 | 0.552 | 0.327 | 0.393 |
| Median layer, attention / MLP | 0.18 / 0.16 | 0.15 / 0.13 | 0.25 / 0.14 | 0.44 / 0.40 |
| Wrong-layer null, attention / MLP | −0.14 / 0.04 | −0.12 / −0.05 | −0.33 / −0.15 | 0.30 / 0.26 |
| Median damage, attention → constant / → zero† | 0.015 / 0.019 | 0.031 / 0.045 | 0.230 / 0.263 | 0.014 / 0.024 |
| Median damage, MLP → constant / → zero† | 0.043 / 0.042 | 0.116 / 0.149 | 0.084 / 0.129 | 0.050 / 0.034 |

†KL in nats, except 1−cosine for e5-small. Layer 0 excluded.

The pooled share is high because a few high-energy layers dominate; the typical layer is only about 15% constant in the causal models. Constants help little over zeroing.

### A5. KV-group coupling

| Median over layers | SmolLM2 | Qwen2.5 | Qwen3-diffusion | e5-small (pseudo-groups) |
|---|---|---|---|---|
| Write similarity, in-group minus out-group | 0.150 | 0.109 | 0.172 | −0.004 |
| Pattern overlap, in-group minus out-group | 0.063 | 0.033 | 0.138 | −0.010 |
| Effective independent heads | 7.3 of 15 | 6.8 of 14 | 11.1 of 16 | 7.5 of 12 |
| Attention to the first token | 0.67 | 0.56 | **0.08** | 0.35 |

- Heads that share keys and values write alike in every KV-sharing model. The encoder control shows nothing, as it should.
- Some of this is built in, since shared values push writes together. The gap is not evidence of learned cooperation.
- The two causal models send most attention to the first token. The diffusion model does not.

### A6. Expectations that failed
1. **"The MLP responds to this token's own attention write."** It responds equally to another token's.
2. **"Erasure is a decision about the token."** Not in SmolLM2; partly in Qwen2.5.
3. **"The flow arrow reveals content direction."** Mostly not; the random tangent shows much of the same layer pattern.
4. **"Low parallel error is enough to choose layers jointly."** False at half depth in Qwen2.5 (see B1).
5. **"The order-exchange score transfers across architectures."** Not shown for the post-norm encoder.

---

## Section B — Architecture optimizations and ablation results

Only **B1** has a joint ablation. B2–B4 are proposals. No model was retrained, and no speedup was measured anywhere.

### B1. Selective parallel blocks — tested

**Idea.** Run attention and MLP in parallel only in layers where order matters least. Layers are ranked by parallel-block error on the fit prompts and scored on the test prompts. Layer 0 is excluded from every arm.

| Model | Layers in parallel | Low-error set, KL / top-1 | High-error set, KL / top-1 | 5 random sets, mean KL / top-1 | Random KL range |
|---|---|---|---|---|---|
| SmolLM2 | 8 of 32 | **0.062 / 86.5%** | 0.349 / 70.6% | 0.116 / 77.1% | 0.073–0.161 |
| SmolLM2 | 16 of 32 | **0.138 / 80.5%** | 0.644 / 65.8% | 0.389 / 70.0% | 0.266–0.507 |
| SmolLM2 | 31 of 32 | 0.951 / 52.2% | same set | — | — |
| Qwen2.5 | 6 of 24 | **0.122 / 74.6%** | 4.462 / 18.7% | 0.679 / 54.8% | 0.219–1.228 |
| Qwen2.5 | 12 of 24 | **1.501 / 30.2%** | 4.799 / 18.1% | 2.496 / 40.5% | 0.462–4.191 |
| Qwen2.5 | 23 of 24 | 5.068 / 10.3% | same set | — | — |

**What worked.** The low-error set beat all 5 random sets in three of four comparisons, on both KL and top-1.

**What failed.** For Qwen2.5 at 12 layers, two random sets beat the chosen one (KL 0.462 and 0.756), and random top-1 was better on average.

**Why it failed (post hoc).** I rebuilt the random sets from the saved seed. Qwen2.5's partial sets sort cleanly by two layers:

| Set contains | Sets | KL range |
|---|---|---|
| Layer 1 | 5 | 3.15–4.80 |
| Layer 23, not layer 1 | 3 | 1.11–1.50 |
| Neither | 6 | 0.12–0.76 |

- Layer 23 has an average-looking score (0.50) but the largest single-layer KL outside layer 0 (0.57). It writes straight into the output, so nothing downstream can correct it. The 12-layer choice included it.
- Layer 1 costs only 0.26 alone with the first token protected, but every joint set containing it collapsed. One possible cause is damage to the first-token attention sink, which the joint run left unprotected. **This is untested.**

**Limits**
- Beating 5 random sets gives a rank p-value no better than 1/6 per comparison.
- Low-error sets sit deeper (SmolLM2, 8 layers: mean depth 25.9, against 13–22 for random). There was no depth-matched control.
- Even the best result changes about 1 in 7 top predictions. This is not a drop-in replacement.

**Next version.** Rank by error × measured output sensitivity, and always keep the first two layers and the last layer sequential.
**Kill gate.** Drop it if, on at least 200 new prompts, it does not beat 95% of 100 *depth-matched* random sets, or if a short fine-tune cannot bring KL below 0.02. Also drop it if measured latency improves by less than 5%.

### B2. Constant-plus-correction writes — single-layer evidence only

**Idea.** Give each sublayer a learned constant write and use a narrower network for the rest.
**Evidence.** The attention constant beat zeroing in 22/32, 21/24, 21/28 and 10/12 layers, but by small margins. The MLP constant gave SmolLM2 no median benefit.
**Failure mode.** The pooled 55–60% figure for the causal models invites overclaiming, because the typical layer is about 15% constant.
**Kill gate.** Drop it if constant + narrow correction does not beat a plain narrow layer with the same parameter count.

### B3. Shared output bases inside KV groups — not ablated

**Idea.** Heads in a group already write alike, so factor their output matrices as one shared basis plus small per-head parts.
**Evidence.** Positive write gap in every layer of all three KV-sharing models, with a clean negative control.
**Failure mode.** The similarity is partly caused by the shared values, and similar directions do not imply redundant function.
**Kill gate.** At equal rank, grouping by true KV group must beat grouping heads at random. If not, the group structure adds nothing.

### B4. Per-layer directional attention for diffusion models — not ablated

**Idea.** In layers with little backward flow, drop the backward half of attention and cache more.
**Evidence.** The arrow varies widely by layer (−3.1 to +2.5).
**Status.** `run_joint_probe.py` contains this cut experiment, but **no diffusion result was saved**, and the `cut` fields in both joint files are empty.
**Failure mode.** The measurement is first order, covers one forward pass with no mask tokens varied, and ignores block-diffusion scheduling. Rare backward links may matter most during denoising.
**Kill gate.** Cutting low-backward layers must beat both random layers and the same-size forward cut, across several noise levels.

---

## Section C — GUI co-design palette

Source: `showcase_gui_stream.json` — SmolLM2-360M, one 16-token prompt ("The capital of France is … the capital of Japan is"). Values decode as `int8 × scale`, row-major.

### C1. Data shapes and bytes

| Field | Shape | Raw bytes |
|---|---|---|
| `bracket`, `mlp_vs_random` | 32 layers × 16 tokens, each | 1,024 together |
| `flux` (target, source) | 32 × 16 × 16 | 8,192 |
| `head_coupling` | 32 × 15 × 15 | 7,200 |
| `ledger_cos` | 16 × 65 × 65 | 67,600 |
| `write_energy` | 65 × 16 | 1,040 |
| `ribbons_xyz` | 65 × 16 × 3 | 3,120 |
| **Total** | | **88,176** (131,456 as base64 JSON) |

- **Rate:** 5,511 bytes per token, or 0.055 MB/s at 10 tokens/s.
- **Sweep:** one layer per frame at 60 Hz crosses all 32 layers in 0.53 s. This is arithmetic; no renderer was timed.
- **Easy saving:** the ledger is 77% of the payload and symmetric. Sending one triangle takes it from 67,600 to 34,320 bytes and the total to 54,896.
- **Growth:** `flux` grows with the square of prompt length. At 128 tokens the same layout is about 1.11 MB, so send only the top 3 targets per source plus the leftover mass.

### C2. Four views

| View | What the person sees | Interaction | Honesty rule |
|---|---|---|---|
| **1. Order seams** | A seam between each layer's attention and MLP, brighter where order matters | Hover to compare real, random and swapped values | Fade the seam where the real/random ratio is near 1 |
| **2. Influence arcs** | Arcs from a source token to the tokens that feel it; width = amplitude | Pick a token and scrub through layers | Always print the mass not drawn; label it "small changes only" |
| **3. Write–erase tethers** | A thread from each write to the later write that most opposes it | Click a write to replay what undid it | Needs the swapped null, which is **not in the current stream** |
| **4. Residual ribbons** | Each token's path through 3D as layers add their writes | Orbit, compare two tokens, pause at a layer | Show the variance captured by the 3 axes, also **not in the stream** |

Head coupling works best as an inset: springs between heads, grouped by KV set.

### C3. Decisions for the PI
1. Is the primary axis **layer** (a sweep) or **token** (a story)? I recommend layer, because most measured effects vary by layer and barely change when tokens are scrambled.
2. Should the null be a ghost shape or a fade? I recommend the fade, because it stops noise from looking meaningful.
3. Add the swapped-null survival and the 3-axis variance to the stream before building views 3 and 4.

---

## Section D — Coverage and gaps for the follow-up specialist

**Covered:** activations during single forward passes, on short English prompts, in four small models.

| Not covered | Why it matters | How to extend this work |
|---|---|---|
| **Static weight-cloud geometry** | Everything here depends on the prompt | Test whether attention output directions overlap MLP input directions more than random ones. That would explain A1's token-independent sensitivity |
| **RoPE and position phase** | Scrambling changes tokens, never position itself | Re-run the light cone with shifted or rescaled positions; separate distance from content |
| **Embedding / unembedding spectra** | Embedding survival is large (9 to 92 in the decoders) and unexplained | Express ledger writes in the unembedding's singular basis; check the top 8 dimensions there |
| **Qwen2.5-1.5B Base vs Instruct weight deltas** | **No 1.5B data was saved** | Per-layer delta spectra, then compare against order-exchange and ledger changes |
| **Multi-step denoising in Qwen3-diffusion** | Only one pass was measured, not a trajectory | Track the flow arrow and ledger across noise levels; run the unused `cut` arm |
| **Steering and surgical patching** | Only whole-sublayer swaps were tested; weights were never edited | Patch the shared attention-write direction and see whether the MLP reaction disappears |

**Loose ends in this run, in priority order**
1. Repeat B1 with the first token protected, to test the layer 1 explanation.
2. Add depth-matched random sets and many more prompts.
3. Separate LayerNorm shrinkage from true writes in the encoder before using its ledger.
4. Build the interaction plaquettes (concept 5), which were designed but never run.
5. Check novelty against the literature. All labels were assigned offline from memory.
6. Extend the verifier to the two joint files. It does not check them today.
