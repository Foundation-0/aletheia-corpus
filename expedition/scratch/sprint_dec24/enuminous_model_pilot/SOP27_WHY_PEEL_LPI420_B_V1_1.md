# SOP-27 WHY-PEEL: LPI-420 BLUEPRINT B v1.1

**T4 TAG: `FALSE_BEDROCK_SUSPECT` — boundary layer: the signal definition itself (Why 4–5 below).**
The assumption that "lag-similarity `r` computed on the model's own trained embeddings is copy evidence strong enough to justify a fixed, ungated `+4 r^4` attention-logit spike at fixed lags {3,7,12,23}" is false. A narrower sub-lemma *is* certified true bedrock (Section 6): any fixed positive bias on slots whose copy precision is ≈0.1 necessarily steals ≈90% of its extra attention mass to non-copies. The false step is feeding a weak, miscomputed signal into that mechanism and removing every learnable gate that could suppress it.

Scope: CPU-only diagnostic (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`), single thread, deterministic. Scripts and raw outputs in [`why_peel_b_v1_1/`](why_peel_b_v1_1/) (`why_peel.py`, `why_peel_supp.py`, `results.json`, `supp_results.json`). No existing artifact was modified (`sha256sum -c SHA256SUMS_v1_1` passes); zero weight files written under the pilot tree.

Parity checks: (i) every checkpoint's native-mode NLL reproduced the published value to ≤1.7e-7; (ii) fast R4 check — pilot `dry_checks()` run directly — returned a parity dict byte-identical to `checks_v1_1/normal.json` (`initial_sha256=8245f648…`, `matched=true`). The pilot's `--dry-run` entrypoint itself cannot run in this sandbox because its staging-path guard requires a writable `[REDACTED_SECRET:unix_home_path]/hf-releases` (`os.access(W_OK)` is false under the sandbox); that is an environment restriction, not a code difference.

## 1. Exact operator audit (T1)

Transcribed from [`pilot_stage1_v1_1.py`](pilot_stage1_v1_1.py) in full:

- **Signal source.** `similarities(x)` (lines 141–154) is computed on `emb[:, :, :16]` — the first 16 dims of the *trained token embeddings* of the 128 input bytes (`ByteModel.forward`, line 202), not on raw byte values. This differs semantically from `extra_refs/Moth/features.py`, where recurrence is computed on the raw numeric series.
- **Detrend.** `d[t] = x[t] − mean(x[t−22..t])` (window `max(lags)=23`, denominator `min(t+1,23)`).
- **Lag statistic.** For lag `ℓ`, query position `t ≥ ℓ`:
  `r[t,ℓ] = (1/16) Σ_c exp(−|d[t,c] − d[t−ℓ,c]| / (std_c(d[t−ℓ+1..t]) + 1e-8))`, and `r[t,ℓ]=0` for `t<ℓ`. Mean over the 16 channels of a Laplace-style kernel on the detrended lag difference, scaled by the trailing window std. (Scalar reference in `dry_checks`, lines 230–234, confirms this indexing to <1e-10.)
- **Bias.** `paired[t,ℓ] = u·r[t,ℓ] + v·r[t−1,ℓ]`; `bias[t, j] += 4 · paired[t,ℓ]^4` at slot `j = t−ℓ+1`, summed over `ℓ ∈ {3,7,12,23}` (lines 157–163). Verified empirically with a length-130 probe vector: `diag_embed(..., offset=1−ℓ)` places entry `t` exactly at `[t, t−ℓ+1]` for all four lags — **no off-by-one in the diagonal alignment**.
- **Site.** Block 0 only, **head 0 only**: `scores[:, :1] + bias[:, None]` (line 182); blocks 1–3 receive `bias=None` (line 205). Amplitude `4` and power `4` are fixed constants (`strength: 4` in `stage1_v1_1.json`); `mix=(u,v)` is a fixed arm constant, never trainable (line 195–196). The bias is differentiable w.r.t. the embeddings it is computed from.
- **Target alignment.** Logits at `t` predict `x[t+1]`; slot `j=t−ℓ+1` holds token `x[j]`, whose successor is `x[t−ℓ+2]`. The intended induction logic — "`d[t]≈d[t−ℓ]` ⇒ `x[t+1]` repeats `x[t−ℓ+1]`" — is aligned correctly. **There is no off-by-one bug in `r_t` vs target.** The stale arm uses `r[t−1,ℓ]`, which tests `d[t−1]≈d[t−1−ℓ]` ⇒ `x[t]≈x[t−ℓ]` — evidence about the *previous* byte, applied to predict the next one.
- **Sign-erasure defect (found by the swap test).** Because the mix is raised to the **fourth power**, `(u,v)=(−1,0)` is *bit-identical* to `(1,0)`: `(−r)^4 = r^4`. A "sign-flipped repulsion" arm is impossible in this operator as coded; the `(-1,0)` column below therefore duplicates `(1,0)` exactly (verified numerically). True repulsion (negative gain on the whole bias) was tested separately in Section 3.

### Empirical `r` distributions (held-out + WikiText-2 train sample)

`r` from trained embeddings is nearly arm-independent (all three checkpoints give the same statistics to ~3 decimals; embeddings drifted only **4.3%** (relative L2) from initialization, and per-dimension correlation with byte value is 0.062 for dims 0–15), and is distributionally unlike `r` from raw bytes:

| Source (C4 en, lag 7/12) | mean | q50 | q90 | frac `r>0.707` | mean `4r⁴` |
|---|---:|---:|---:|---:|---:|
| raw bytes | 0.514 / 0.529 | 0.606 / 0.600 | 0.931 / 0.929 | 0.390 / 0.400 | 1.02 / 1.04 |
| trained embeddings (any arm) | 0.423 / 0.431 | 0.397 / 0.405 | 0.520 / 0.529 | 0.062 / 0.066 | 0.25 / 0.26 |

Embedding `r_t` and `r_{t−1}` are almost uncorrelated (Pearson 0.01–0.05 across lags/splits; raw-byte `r` gives 0.03–0.15). The shipped operator therefore applies a compressed, near-init-random-projection similarity — not the bimodal raw-series recurrence that `Moth` computes and that the design presumably intended.

### Next-byte precision: `r_t` vs `r_{t−1}` (T1 core table)

Event: `x[t+1] == x[t−ℓ+1]`. Pooled over the 3 held-out studies (256×128 tokens each), raw-byte `r`:

| lag ℓ | base rate | P(hit \| `r_t>0.707`) | P(hit \| `r_{t−1}>0.707`) | recall (`r_t`) |
|---:|---:|---:|---:|---:|
| 3 | ≈0.06 | 0.097 | 0.090 | 0.50 |
| 7 | ≈0.06 | 0.079 | 0.084 | 0.47 |
| 12 | ≈0.07 | 0.084 | 0.086 | 0.49 |
| 23 | ≈0.06 | 0.084 | 0.086 | 0.47 |

Two facts follow. First, **the signal is weak**: even at `4r⁴>1`, a boosted slot actually contains the target byte only 8–10% of the time (~90% of boosted slots are wrong). Second, **timing barely matters**: `r_{t−1}` precision is within 0.007 of `r_t` everywhere and *higher* at lags 7/12/23, because both statistics mostly detect "locally repetitive region," not an exact lag copy. (`r` from embeddings fires 6× rarer — 6% vs 38% above 0.707 — with per-lag precision 0.08–0.12 on C4 en; same qualitative weakness.) Shifting the slot by ±1 (`j=t−ℓ` or `t−ℓ+2`) does not rescue precision (unconditional hit rates 0.026–0.068, all near base rate) — confirming there is no hidden alignment that makes the spike selective.

Exact discrete matches are far more selective than continuous `r` (C4 en): 2-byte match `x[t−1:t+1]==x[t−ℓ−1:t−ℓ+1]` has precision 0.10 / 0.16 / 0.22 / 0.25 at lags 3/7/12/23 (lift 1.7–4.0×, recall ≤0.03); 3-byte match reaches precision 0.47 at lag 12 (lift 6.9×, n=53). Continuous `r>0.707` instead buys recall ≈0.5 at precision ≈base×1.2–1.6 — it is a repetitiveness detector, not a copy detector.

## 2. The 3×4 counterfactual swap matrix (T3 — critical)

Every frozen checkpoint (from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1/`, hashes verified against `freeze.json`) evaluated under four inference-time modes, all 3 studies, 256 rows each. `(-1,0)` ≡ `(1,0)` bit-exactly (Section 1, sign erasure).

| Study | Checkpoint | (1,0) | (0,0) | (0,1) | (−1,0) |
|---|---|---:|---:|---:|---:|
| GSM8K | Treatment | 2.470191 | 2.470061 | 2.470546 | 2.470191 |
| GSM8K | Plain | 2.464524 | **2.463194** | 2.463872 | 2.464524 |
| GSM8K | Stale | 2.463485 | **2.462653** | 2.462678 | 2.463485 |
| ARC-C | Treatment | **2.279547** | 2.281458 | 2.282115 | **2.279547** |
| ARC-C | Plain | 2.275474 | **2.275017** | 2.275398 | 2.275474 |
| ARC-C | Stale | **2.274024** | 2.274116 | 2.275045 | **2.274024** |
| C4 en | Treatment | **2.579627** | 2.579865 | 2.580442 | **2.579627** |
| C4 en | Plain | 2.576657 | **2.576150** | 2.577190 | 2.576657 |
| C4 en | Stale | 2.573178 | **2.572549** | 2.572714 | 2.573178 |

Reading the matrix by effect:

**(a) Inference-time bias effect is small and mostly harmful on weights that were not trained with it.** Turning `(1,0)` ON for Plain-trained weights worsens every study (GSM +0.00133, ARC +0.00046, C4 +0.00051). Turning it OFF for Treatment-trained weights changes GSM by −0.00013 (helps), ARC by +0.00191 (hurts — Treatment weights partially adapted to using the spike), C4 by +0.00024 (hurts). Turning stale `(0,1)` off for Stale-trained weights *improves* all three studies (GSM −0.00003, ARC −0.00093, C4 −0.00017): **the stale bias hurts its own model at inference time.**

**(b) Training-time effect dominates and explains the ranking.** At the common `(0,0)` evaluation (bias fully off, pure weights):

| Contrast at (0,0) | GSM8K | ARC-C | C4 en |
|---|---:|---:|---:|
| Treatment − Plain | **+0.00687** | **+0.00644** | **+0.00371** |
| Stale − Plain | **−0.00054** | **−0.00090** | **−0.00360** |

Treatment loses to Plain on 85–110% of its published native gap *with the bias switched off*. Stale beats Plain on all three studies with the bias switched off. The published ordering is therefore primarily a **training-time** phenomenon, not an inference-time one.

**Scalar gain sweep** (diagnostic only; bias × gain `c`, `(1,0)` direction). Loss is monotone-worsening past `c≈0.5` on every checkpoint/study, and no gain rescues Treatment weights to Plain-at-0 level (best Treatment@0.5 GSM 2.469872 ≫ Plain@0 2.463194):

| Study | Ckpt | 0.0 | 0.25 | 0.5 | 1.0 | 2.0 | 4.0 |
|---|---|---:|---:|---:|---:|---:|---:|
| GSM8K | Plain | 2.463194 | 2.463275 | 2.463453 | 2.464524 | 2.472754 | 2.489299 |
| GSM8K | Treatment | 2.470061 | 2.469947 | 2.469872 | 2.470191 | 2.474194 | 2.481749 |
| ARC-C | Plain | 2.275017 | 2.274991 | 2.274995 | 2.275474 | 2.282406 | 2.299410 |
| ARC-C | Treatment | 2.281458 | 2.280929 | 2.280343 | 2.279547 | 2.282640 | 2.290884 |
| C4 en | Plain | 2.576150 | 2.576148 | 2.576183 | 2.576657 | 2.582134 | 2.594825 |
| C4 en | Treatment | 2.579865 | 2.579713 | 2.579584 | 2.579627 | 2.582647 | 2.589369 |

True repulsion (gain <0, the test `(-1,0)` was supposed to be): on Plain weights it is a wash (best cell GSM@−1: 2.463139, −0.00005 vs off; worse everywhere else); on Treatment/Stale weights it always hurts (they adapted to attraction). There is no sign of the spike — positive or negative — being right at any fixed amplitude.

## 3. Decomposition: where the loss sits (T2)

`Δ = NLL(Plain) − NLL(Treatment)` per token (positive ⇒ Treatment better), native modes. Full per-study tables in `results.json`; headlines:

| Study | overall Δ | t<24 (18.8% tokens) | t≥24 | hit-any | no-hit | high-bias `max 4r⁴>1` | low-bias `<0.1` |
|---|---:|---:|---:|---:|---:|---:|---:|
| GSM8K | −0.00700 | −0.02256 | −0.00341 | +0.00079 | −0.00917 | −0.00838 | −0.02553 |
| ARC-C | −0.00453 | −0.01619 | −0.00184 | −0.00732 | −0.00375 | +0.00270 | −0.01963 |
| C4 en | −0.00348 | −0.00981 | −0.00202 | −0.00220 | −0.00380 | −0.00523 | −0.01354 |

- **Position:** 55–60% of Treatment's total deficit comes from `t<24` tokens (which are 18.8% of tokens), where most lags are inactive or barely active (lag-23 bias starts at `t=22`). A purely inference-time bias cannot explain losses where the bias is mostly absent.
- **Low-bias tokens lose worst** (−0.014 to −0.026): even where `max 4r⁴<0.1`, Treatment weights are much worse. The damage is baked into the weights.
- **Hit positions:** the inference-only ablation (same Treatment weights, bias off−on) shows the spike *does* help where a successor slot contains the target (`hit_and_high`: −0.0136 to −0.0180, i.e. bias-on better) but hurts more broadly on non-hits (`nonhit_and_high`: +0.0031 to +0.0044). With precision ≈0.1, the harmful majority dominates. This matches the earlier step-0/trained probe: 88.23% of the extra attention mass went to nonmatching slots.
- **Plain−Stale decomposition** is the mirror image in an instructive way: Stale's native edge on C4 en (+0.00344) comes from `t≥24` (+0.00382) and *non-hit* tokens (+0.00505), while it actually *loses* on hit tokens (−0.00296) and high-bias tokens (−0.00248). On GSM8K its edge (+0.00052) comes from hit tokens (+0.00818) offset by low-bias losses (−0.00966). Stale is not winning by copying better; it is winning diffusely, like a regularization effect.

### Trained-weight / attention tomography

Embeddings and readout are nearly identical across arms (embedding relative L2 ≤0.65%; readout ≤2.2%); divergence concentrates in block 0 (`blocks.0.qkv.weight` relative L2: Treatment–Plain 18.6%, Plain–Stale 29.8%; blocks 1–3: 8–16%). Specifically for the biased head (block 0, head 0), both biased arms *shrink* Q/K and flatten attention vs Plain (C4 en, first 64 rows):

| B0H0 statistic | Plain | Treatment | Stale |
|---|---:|---:|---:|
| Q head-0 Frobenius | 4.32 | 3.94 | 3.68 |
| K head-0 Frobenius | 4.36 | 4.00 | 3.73 |
| Entropy, plain-mode eval | 3.50 | 3.84 | 4.01 |
| Successor mass, native eval | 0.062 | 0.129 | 0.126 |
| Matching successor mass, native | 0.004 | 0.010 | 0.009 |
| Nonmatching successor mass, native | 0.058 | 0.119 | 0.117 |

Both biased trainings teach head 0 to partially disable itself (smaller QK, flatter distribution), and the fixed spike then re-concentrates it onto successor slots — 92% of that mass on slots whose byte is not the target. Stale disables head 0 *more* than Treatment does.

## 4. Why did Stale (0,1) beat Plain (0,0) on C4 en and GSM8K?

Fact pattern: Stale-trained weights beat Plain-trained weights **with the bias off** on all three studies (−0.00054 / −0.00090 / −0.00360), and the stale bias itself slightly *hurts* Stale weights at inference. So the stale advantage is a training-time effect with three cooperating causes, all verified above:

1. **The stale signal is content-misaligned noise, so it regularizes instead of interfering.** Embedding-space `r_t` and `r_{t−1}` correlate at only 0.01–0.05, so during Stale training the spike is effectively a random successor-slot nudge uncorrelated with the current query. The model cannot chase it; the useful response is to flatten/shrink B0H0 (entropy 4.01 vs Plain 3.50; Q₀ 3.68 vs 4.32) and reallocate capacity to the other heads/blocks — behaviorally akin to attention-noise/entropy regularization on one head. The gradient noise averages out over 1,024 steps.
2. **The current signal is content-aligned, so it interferes systematically.** `r_t` fires precisely in repetitive contexts and forces copy attention there, but precision is only ≈0.1: in ~90% of forced-copy events the copied byte is wrong, and the head cannot learn to gate a fixed `+4r⁴` (up to +4 logits ≈ 55× odds) that is not a parameter. B0H0 must distort around a signal that is wrong in a *correlated* way — the worst kind of training interference. Hence Treatment weights are worse even at zero/low bias and at `t<24`.
3. **The two signals have similar marginal statistics** (same successor-mass footprint, similar precision 0.08–0.10), so the *only* difference training sees is alignment: aligned-but-mostly-wrong (Treatment, harmful) vs misaligned noise (Stale, mildly beneficial regularization). On ARC-C the regularization benefit (−0.00090 at `(0,0)`) is almost exactly cancelled at native eval by the inference cost of the stale spike (−0.00093), giving the published −0.00003 tie — consistent with the same mechanism, smaller net.

Note the residual uncertainty: these are three separately trained networks at one seed; the `(0,0)` gaps (0.0005–0.0036) are the same order as seed-to-seed training variance for a 1.34M model, and no seed replication exists. The mechanism above is the best-supported explanation (it predicts the entropy/QK shrinkage, the t<24 and low-bias concentration, and the ARC cancellation), but "Stale training is a better regularizer" should be read as a training-dynamics finding, not a precise effect size.

## 5. Recursive why-peel

- **Why 1 — Treatment loses.** Why? At native eval it is worse on all studies, by −0.0035…−0.0075 ΔNLL.
- **Why 2 — Is it the spike at inference?** Mostly no. Switching the spike off on Treatment weights recovers ≤0.0002 (GSM) and *costs* 0.0019 on ARC-C. Switching it on for Plain weights costs only 0.0005–0.0013. Inference harm is real but minor.
- **Why 3 — Then why do Treatment weights lose with the bias off?** Training with the fixed aligned spike distorted block 0 (QKV rel. diff 19–30%, Q₀/K₀ shrunk, entropy flattened), and the deficit concentrates where the spike is absent (`t<24`: −0.010…−0.023; low-bias: −0.014…−0.026). The weights carry the damage.
- **Why 4 — Why does training distort instead of just ignoring the spike?** The spike is fixed and ungated, and it is *systematically* wrong: precision ≈0.08–0.12, so ~90% of its extra mass lands on non-copy slots (measured 88–92%). An aligned, mostly-wrong, unlearnable force on head 0 cannot be averaged away; a misaligned one (Stale) can, and acts as regularization. Hence Stale ≥ Plain > Treatment in weights.
- **Why 5 — Why is the signal so weak and misaligned with its intent?** **(FALSE-BEDROCK BOUNDARY.)** `r` is computed on the model's own first-16 embedding dims, which move only 4.3% from random init and carry ~no byte-value structure (corr 0.062) — so `r` is a compressed random-projection similarity (mean 0.42, q90 0.53, fires >0.707 only 6% of the time), not `Moth`'s raw-series recurrence (mean 0.51, q90 0.93, fires 39%). Additionally the operator hard-codes amplitude 4, power 4 (which erases sign — `(-1,0)≡(1,0)`), lags {3,7,12,23}, and a single forced head, with no learnable per-lag/per-head gate initialized at zero. The design assumption "embedding-space lag similarity at fixed primes is a trustworthy copy cue" is the false bedrock.

## 6. Certified sub-lemma (true bedrock inside the peel)

For any fixed positive logit bias `b>0` added to a set of slots of which only fraction `p≈0.1` contain the target byte, the extra softmax mass directed to non-target slots is `(1−p)` of the extra mass in the limit where the base scores are held fixed — measured directly: 88.23% of extra mass nonmatching (trained Treatment probe), 92% in the tomography above (0.119 of 0.129 successor mass). No training can fix this *within* the fixed-bias form; the bias can only be gated down. This is why the gain sweep is monotone-harmful past `c≈0.5` and why even the optimal fixed gain (≈0–0.5) recovers at most ~0.0003. The bedrock that *is* certified is about ungated fixed spikes on low-precision signals — not about lag features per se, which is why the T4 tag is `FALSE_BEDROCK_SUSPECT` at Why 5, not `TRUE_BEDROCK_CERTIFIED`.

## 7. Minimal repair and lesson for `enuminous` design (Blueprints A, C, any B2)

1. **Compute recurrence on symbols, not on the model's own embeddings** (raw bytes, or distance-preserving codes), or train the projection explicitly for match prediction. Feeding trained embeddings makes the "fixed" statistic a moving, feedback-coupled one — and here it stayed near-init noise.
2. **Never inject an ungated fixed-amplitude logit spike.** Use a learned per-head/per-lag gate initialized at 0 (or a trainable scalar strength). The sweep shows the right fixed amplitude is ≈0; a gate lets examples turn it on only where precision is high.
3. **Prefer exact-match features in a value/residual (copy) channel over continuous similarity in the logit channel.** Byte-2/3 exact matches have precision 0.16–0.47 (lift up to ~7×) vs continuous `r` at 0.08–0.12 — induction-style copying wants discrete identity, delivered as *content* the head can choose to read, not as forced attention.
4. **Beware even powers on signed mixes:** `pow(4)` silently deletes the repulsion arm (`(−1,0)≡(1,0)`). Sign-preserving transforms only, and unit-test each arm for distinctness (the pilot's own parity check required 3 distinct forwards — for the *trained* arms — but no check existed for hypothetical sign variants).
5. **Treat "sham beats plain" as a regularization diagnostic, not a signal result:** when a misaligned version of your intervention helps and the aligned version hurts, your intervention is acting as structured noise; fix alignment/gating before scaling steps, seeds, or studies. For B2 specifically: raw-byte exact-match features + zero-init learned gates + value-channel injection is the minimal change that tests the actual `Moth` hypothesis; re-running B as-is with more steps would only entrench the Why-3 weight distortion.

*Diagnostics: [`why_peel_b_v1_1/why_peel.py`](why_peel_b_v1_1/why_peel.py), [`why_peel_b_v1_1/why_peel_supp.py`](why_peel_b_v1_1/why_peel_supp.py), outputs [`why_peel_b_v1_1/results.json`](why_peel_b_v1_1/results.json) / [`supp_results.json`](why_peel_b_v1_1/supp_results.json). Gain sweep is diagnostic only and supports no new claim.*
