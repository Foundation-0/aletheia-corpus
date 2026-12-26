# W6-B · Where negative attention–MLP alignment comes from
LPI-207 / LPI-209 · CPU, offline · 20 December 2026

**A four-layer model crossed zero.** At 200 AdamW updates the two-seed average fell from +0.058 at V=16 to −0.150 at V=512. Both seeds crossed between those endpoints. At V=128 even zero decay gave −0.064. Heavy decay gave +0.038. This establishes a small-model reproduction of the sign under this task and budget. The experiment leaves the training origin in pretrained models open.

**The strongest live evidence comes from changing what the MLP reads.** On Qwen and SmolLM2, removing the fresh attention write from the MLP input flips its mean alignment with that write positive. On Hone the alignment starts negative even without the fresh write and becomes more negative when it is restored. All three retain opposition outside the leading 16 residual directions. A shared component and a token-dependent response coexist.

## A · Native replay and geometry

The inputs are the three local paths, exact token arrays and middle cuts in [W4-A](w4a_results.json). The probe pins its SHA-256, re-encodes the W3-B prompts, captures attention output and MLP down-projection on a fresh native forward, and checks both residual reconstruction and MLP replay by tensor equality. W4-A trained raw and noninitial scores agree layer by layer within 6.5×10⁻⁸. W4-A fresh/permuted nulls below are archived controls. All other model scores here are live. Inputs, dependency hashes, every layer and full-stack summaries are in [the JSON](w6b_results.json).

| Model | Snapshot or local release | Prompts × length | Middle calls, zero-based | W4-A fresh / permuted | Full-stack raw |
|---|---|---:|---|---:|---:|
| Qwen2.5-0.5B | 060db6499f32faf8b98477b0a26969ef7d8b9987 | 16 × 15 | 4–19 | +.00213 / +.00121 | −.11644 |
| SmolLM2-360M | f8027fd0eaeea54caa13c31d31b9fdc459c38b49 | 16 × 15 | 5–26 | −.00061 / −.00255 | −.06879 |
| Hone-0-v2-600Cell-Muon-125M | local hf-releases directory, six blocks reused twice | 16 × 16 | 2–9 | +.00004 / +.00081 | −.04611 |

Write x = incoming residual, a = attention write, m = MLP write, h = x+a+m. The main statistic is the mean per-token cosine, then the equal mean across middle calls. All positions enter “raw”. “Noninitial” means t≥1. The first tokens vary with prompt. None is a tokenizer-declared BOS. Excluding t=0 alone still allows later queries to attend there. Captures are FP32 and geometry FP64. Reused Hone calls and tokens in one prompt are dependent observations.

### Common component and first position

| Model | Raw | t=0 | t≥1 | Centered | Drop write PC1 | Center then drop | Centered wrong prompt | Mute V₀ | Mute V₁ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Qwen | −.15363 | −.16747 | −.15265 | −.10680 | −.10582 | −.08326 | −.01540 | −.10447 | −.15175 |
| Smol | −.12762 | −.23324 | −.12007 | −.09515 | −.08669 | −.07590 | −.01544 | −.07548 | −.12810 |
| Hone | −.06506 | −.11366 | −.06182 | −.05145 | −.05504 | −.04451 | −.00030 | −.05917 | −.05791 |

From the t≥1 column onward all fits and scores exclude position zero. Centering subtracts each write's own layer mean over all noninitial prompt-token pairs before renormalization. The shared write PC1 comes from stacking those two centered clouds vertically. Both writes lose the same axis. Centered opposition holds in 15/16, 19/22 and 8/8 middle calls. The wrong-prompt null averages all 15 alternatives at the same position after centering. Pairing matters beyond fixed position structure.

Muting replaces the projected value at one source position with zero inside the current block, preserving incoming x, queries, keys and attention weights. Each edited attention write is compared with its own recomputed MLP. Position 1 gives a nearby source control with different causal coverage. Position 0 contributes substantially in Qwen and Smol, but the sign survives. This test leaves any softmax mass absorbed by that position intact and cannot exclude upstream sink effects.

For an exact additive accounting let u and v be row-normalized a and m. Then E[u·v] = E[u]·E[v] + E[(u−E[u])·(v−E[v])]. On t≥1 the two terms are −.06963 and −.08302 in Qwen, −.04527 and −.07481 in Smol, −.01615 and −.04568 in Hone. Centering before normalization answers a different question. Differences of renormalized cosines cannot be read as additive shares.

### Same layer, neighbors and the incoming residual

| Model | a vs previous m | a vs own m | a vs next m | x vs a | x vs m | Own most negative |
|---|---:|---:|---:|---:|---:|---:|
| Qwen | −.16854 | −.15363 | −.10646 | −.07703 | +.07017 | 6/16 |
| Smol | −.11840 | −.12762 | −.09840 | −.04885 | +.21500 | 8/22 |
| Hone | −.05657 | −.06506 | −.07625 | +.08758 | +.02828 | 3/8 |

These use all positions and identical anchor calls for all three lags. Qwen most strongly opposes the prior MLP on average, Hone the next, Smol its own. The mean MLP write points partly along the incoming stream in all three. Attention points partly against it in Qwen and Smol. On noninitial tokens the projection of both unit writes onto the incoming unit vector contributes only +.00102, −.00202, +.00345 to their cosine. A scalar radial explanation misses most of the opposition.

### Intervention on the MLP input

Fix x and the reference a. Let f include the second normalization and MLP, b=f(x), m=f(x+a), s=f(x+a′), where a′ rotates prompts by one at fixed position. With D=‖a‖‖m‖, define B=E[a·b/D], R=E[a·(m−b)/D]. Their sum is exactly the native cosine. The matched gap E[a·(m−s)/D] tests specificity to the actual write. Gain is E[a·(m−b)/‖a‖²]. Its sign is measured separately per token. All scores below use t≥1.

| Model | cos(a,b) | cos(a,s) | B | R | Matched gap | Gain | Negative gain |
|---|---:|---:|---:|---:|---:|---:|---:|
| Qwen | +.05317 | −.04199 | +.05363 | −.20627 | −.10863 | −.403 | 99.7% |
| Smol | +.01226 | −.04438 | +.01486 | −.13494 | −.07681 | −.234 | 93.1% |
| Hone | −.04302 | −.04715 | −.04064 | −.02118 | −.01627 | −.023 | 92.8% |

The matched gap is negative in all 46 middle calls. Thus the MLP input path responds against the actual write more than against a substituted prompt when both are scored along the original write. In Hone most of the mean opposition already exists in B. A swap can be off distribution. This local intervention includes RMS normalization and the MLP together. It establishes a directional response, leaving behavioral erasure, feedback purpose and training causation untested.

### Which dimensions carry the inner product?

Fit right singular vectors to uncentered post-block h independently per layer. For the orthogonal projector P onto the leading k directions, a·m = (Pa)·(Pm) + ((I−P)a)·((I−P)m). Each pair below is top / tail, averaged over all tokens and middle calls. The first three pairs are **unscaled dot products** in model units. The last pair divides both terms by the original norm product before averaging.

| Model | k=1 dot | k=4 dot | k=16 dot | k=16 cosine contributions | h energy top 1 / 16 | cos after removing h top 1 |
|---|---:|---:|---:|---:|---:|---:|
| Qwen | −.115 / −2.965 | −.511 / −2.568 | −.238 / −2.842 | −.03540 / −.11823 | 99.74% / 99.90% | −.15325 |
| Smol | −24.405 / −70.354 | +41.222 / −135.981 | +102.683 / −197.443 | −.02074 / −.10688 | 99.78% / 99.93% | −.10324 |
| Hone | +.242 / −7.365 | +.545 / −7.668 | +1.179 / −8.301 | +.00623 / −.07129 | 11.04% / 41.55% | −.06847 |

Smol’s top-16 dot is positive while its normalized contribution is negative. Large writes receive more weight in the dot product. Refit and score using only t≥1 and the k=16 top / tail cosine contributions are −.02660 / −.12604, −.00426 / −.11582, +.00710 / −.06892. Opposition persists outside those directions. The tail can contain other low-rank structure. The basis depends on both writes through h, so these splits localize the effect without identifying an independent cause.
