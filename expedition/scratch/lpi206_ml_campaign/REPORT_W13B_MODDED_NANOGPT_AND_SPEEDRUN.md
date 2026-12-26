# W13-B · Turn-0 Portal Excavation, SOP-19 Interposition and SOP-27 Why-Peel: `modded-nanogpt` + Epoch AI Speedrun Curve

**Portal:** `LPI-214` · **Date:** 2026-12-20 · **Mode:** read-only public GitHub/HTTP audit, zero writes upstream.
**Portals:** [kellerjordan/modded-nanogpt](https://github.com/kellerjordan/modded-nanogpt) · [Epoch AI NanoGPT speedrun record time](https://epoch.ai/data/nanogpt-speedrun-record-time?view=graph)

---

## 0. Scope and provenance

| Item | Value |
|---|---|
| Clone | `scratch/lpi206_ml_campaign/modded_nanogpt_repo`, shallow, `master` HEAD `4ea6b937337a4889b8cfe3f38a93d120048d8f71` (2026-09-28T21:46Z) |
| Repo state | 6,109 stars, 950 forks, 73 watchers, MIT, default branch `master`, last push 2026-09-28T21:46Z |
| Pull requests | **92 open**, 234 closed/merged |
| Issues | 20 open |
| Branches | 14 total = `master` + **13 non-master** |
| Record files | `records/track_1_short`, `track_2_medium`, `track_3_optimization` |
| Epoch AI page | Public HTML (Astro) plus public CSV `/data/ai-impacts/series/nanogpt-speedrun-record-time.csv` (13,166 bytes, **92 data rows**); no CAPTCHA or bot gate encountered |
| SOP-19 output | `scratch/lpi206_ml_campaign/SOP19_MODDED_NANOGPT_INTERPOSE.json`, SHA-256 `b7e8c10872f8c6a44e1d38eac058d8db2e874b9ca55c59daada82e20b54bdf6f` |

Files read in full in the cloned tree: `README.md` (450 L), `train_gpt.py` (419 L), `track_1_short/model/gpt.py` (964 L), `track_1_short/model/attention.py` (234 L), `track_1_short/model/layers.py` (41 L), `track_1_short/optim/anvil.py` (801 L), `track_1_short/config.py` (91 L), `track_1_short/schedule.py` (90 L), `track_1_short/training.py` (220 L), `track_1_short/sampled_softmax.py` (250 L), and the head of `track_1_short/ngram_table.py` plus `perf/kernels/mlp.py` and `perf/kernels/polar_express.py`. Companion kernels were inventoried in `track_1_short/perf/kernels/` (13 files: cross-entropy, FP8 attention quant, lerp, MLP, n-gram Adam, n-gram embed, polar express, QKV RoPE, replicated Adam, row scatter, sampled cross-entropy, transpose, value embed).

SHA-256 of the key files:

```
7f3b5aeb...af032b  train_gpt.py
af1e189e...cbacb7c2e  track_1_short/model/gpt.py
2858d68f...0d027d28  track_1_short/optim/anvil.py
699443a3...113255d  track_1_short/config.py
```

**Not audited:** all 92 open PR bodies (8 highest-signal ones were read), all 234 closed PR bodies (the 40 most recent were listed), every non-master branch's contents (names and tip dates only), and `kellerjordan`'s repo list beyond the 50-entry API cap. No benchmark was rerun; every speedrun number below is from the repo's own record documentation or PR text.

---

## 1. Excavation (SOP-9, SOP-10, SOP-18)

### 1.1 World-record progression

The task: train a GPT-2-small-class model to ≤3.28 FineWeb validation cross-entropy on 8×H100. The repo's table has **92 records**. The Epoch AI series is the same 92 records, in seconds.

| # | Time | Mechanism named by the record | Date |
|---:|---:|---|---|
| 1 | 45 min | `llm.c` GPT-2 baseline (Karpathy) | 2024-05-28 |
| 2 | 31.4 min | tuned LR + rotary embeddings | 2024-06-06 |
| 3 | 24.9 min | **Muon optimizer introduced** | 2024-10-04 |
| 5 | 15.2 min | **ReLU², zero-init projections, QK-norm, padded embeddings** | 2024-10-14 |
| 9 | 8.2 min | value + embedding skip connections, momentum warmup, **logit softcap** | 2024-11-06 |
| 11 | 7.2 min | **U-net pattern skip connections** + double LR | 2024-11-10 |
| 12 | 5.03 min | 1,024-ctx dense attention → **64K-ctx FlexAttention** | 2024-11-19 |
| 14 | 4.41 min | **value embeddings** | 2024-12-04 |
| 20 | 2.992 min | merged QKV, long-short attention, batched Muon | 2025-01-16 |
| 38 | 2.476 min | **Polar Express** replaces Newton–Schulz | 2025-09-29 |
| 41 | 2.345 min | **NorMuon** | 2025-10-24 |
| 43 | 2.284 min | **Cautious weight decay** | 2025-11-10 |
| 52 | 2.037 min | smoothed scalars, smear-gate LR, frozen scalars | 2025-12-21 |
| 53 | 1.988 min | **multi-token prediction**, untie embed/head at 2/3 | 2025-12-22 |
| 58 | 1.820 min | **paired head attention** | 2026-01-07 |
| 62 | 1.655 min | **bigram hash embedding** | 2026-01-19 |
| 81 | 1.363 min | **MUDD skip connections** | 2026-04-22 |
| 85 | 1.271 min | MUDD gates + lightweight dynamically composable MHA | 2026-05-27 |
| 90 | 1.130 min | 128→96 QK dim, fused QK-norm/RoPE/key-offset, FP8 QKV fwd+bwd | 2026-08-03 |
| **92** | **0.665 min (39.9 s)** | **ANVIL2**: sampled softmax, full FP8 MLP fwd+bwd, 84.6M-row hashed n-gram table, ANVIL optimizer stack, depth reduction + mixed-width QK, full CUDA-graph capture | **2026-08-30** |

Latest official record details: PR **#360** by `devenpzak`, merged 2026-09-28T21:19Z, merge commit `f9b6266f0b0aa3f4316b86394bce9304c84afdf8`, +457,251/−2,466 across 81 files. README text: "-34.0 s, −46% same hardware". Record-folder logs show `train_time:39821 ms` and `val_loss:3.2782` (one representative run).

Largest absolute drops in the Epoch series: #2 −816 s (LR+RoPE), #5 −426 s (ReLU²/zero-init/QK-norm), #3 −390 s (Muon), #4 and #9 −156 s each, #12 −130.2 s (FlexAttention). The overall span is 2,700 s → 39.9 s, a **67.7×** reduction.

### 1.2 Epoch AI curve

- Page: `https://epoch.ai/data/nanogpt-speedrun-record-time?view=graph`. The page is JS-rendered but exposes the series CSV in its markup.
- Fetched: `https://epoch.ai/data/ai-impacts/series/nanogpt-speedrun-record-time.csv` with `curl`.
- Columns: `date,value,record,description,contributors,source`; `value` is **seconds** (first row 2700.0 = 45 min).
- 92 rows, 2024-05-28 → 2026-08-30, exactly matching README records #1–#92, including the non-monotone rows around the post-#21 timing-rule change (175.98 s at #21, 179.4 s at #22). This is a clean independent corroboration of the record table, not a separate measurement.

### 1.3 Anatomy of the current algorithm

`train_gpt.py` is the run outline: setup, model, warmup + CUDA-graph capture, timed loop, final validation. The algorithm lives in `track_1_short/`; `perf/` is systems. The current model is an **11-layer** transformer (depth cut from record #360), attention on only 7 layers `(0,1,2,3,5,8,10)`, MLP on 10 layers, a parallel MLP on layer 8, mixed QK widths (128 on long-window layers 3/10, 64 elsewhere; V width 64 on layers 1/8), sliding-window causal attention with partial key offset, paired-head attention on layers 0/2/5, and value embeddings on layers 1/2/8/10.

### 1.4 Open PRs, merged PRs, branches (SOP-9)

**Open PRs = 92.** Headline PRs (unmerged, source-reported):

| PR | Author | Claim | Files |
|---|---|---|---|
| [#434](https://github.com/kellerjordan/modded-nanogpt/pull/434) | fermionresearch | Track 3: ReLU² symmetry teleportation + curvature-conditioned Eigen-SWA, **2,265 steps** (n=16, 16/16 LOO) | 20, +23,740 |
| [#433](https://github.com/kellerjordan/modded-nanogpt/pull/433) | yigitkucuk | Track 1: **26.968 s** (−948 ms vs #430), PS3_64 two-pass polar on `moe_bank`, merged 512-wide kernels | 345, +2.67M |
| [#430](https://github.com/kellerjordan/modded-nanogpt/pull/430) | kimmichtank | Track 1: **27.604 s**, 1523-step V/O momentum spectrum: norm-preserving spectral reweighting from pre-polar momentum singular directions | 284, +2.26M |
| [#423](https://github.com/kellerjordan/modded-nanogpt/pull/423) | ShinMegamiBoson | Track 1: **29.107 s**, bit-packed hit-scaled sparse Adam + Gluon running-amax MLP + paired-layer reach | 193, +2.12M |
| [#382](https://github.com/kellerjordan/modded-nanogpt/pull/382) | krishaab | ANVIL2 stack candidate: **38.211 s** vs 41.836 s baseline (±8.7%) | 55, +280k |
| [#380](https://github.com/kellerjordan/modded-nanogpt/pull/380) | devenpzak | "**9.65 s??**" exact n-gram count, gated chain, more input hints | 81, +459k |
| [#432](https://github.com/kellerjordan/modded-nanogpt/pull/432) / [#431](https://github.com/kellerjordan/modded-nanogpt/pull/431) | jacknzheng | Track 3: inner K-FAC (inverse fourth roots of activation/gradient factors) + cooldown-ramped outer Levenberg-Marquardt preconditioner; 2,925 / 3,100 steps | 6 / 10 |
| [#429](https://github.com/kellerjordan/modded-nanogpt/pull/429) | zabr1314 | Track 3: contiguous lookahead handoff + exact-eigh SOAP, **2,275 steps** |  |
| [#420](https://github.com/kellerjordan/modded-nanogpt/pull/420) | zhangguanwei | Track 3: NorMuonH + row/col gain decomposition + KL-SOAP-Shampoo + Neu-TMuon, 2,310 steps |  |

Important distinction: the official Track-1 record is **39.9 s**, while the best *open, unmerged* Track-1 submissions claim **26.97 s** (#433) and **27.60 s** (#430). #380's 9.65 s uses extra test-time input hints. Under the README's rules an open PR is not a record until it is validated and merged. Track 3 minimizes *steps*, not wall time, so its numbers are not comparable.

Recent merged PRs (40 listed): #373/#374 (package refactor + README), #360 (record), #350 (canonical token masking), #344 (128→96 QK, packed FP8 attention), #342 (FP8 MLP down projection), #337 (prefix token prediction), #315 (MUDD gates + DC-MHA), #317 (remove sparse attention gates, XSA lowering), #322 (faster ReLU² kernel), #306 (FP8 MLP up projection), #299 (bigram sign trick).

**Non-master branches (13):** `attn_mask` (2024-10-01), `casted` (2024-09-29), `soap2` (2024-11-18), `diffs` (2025-06-15), `kron` (2025-06-20), `new_record` (2025-07-14), `optim_board` (2025-07-17), `optim_board2` (2026-03-11), `track_3_ddp` / `nan2` / `timing` / `trials` / `warmup` (all 2026-04-30). All are stale experiment branches; none carries a live record beyond `master`.

### 1.5 Author graph (SOP-10)

`gh repo list kellerjordan --limit 50` returned 50 public repos (at the API cap; possibly more). Directly relevant:

| Repo | Why it matters |
|---|---|
| [`Muon`](https://github.com/KellerJordan/Muon) | The optimizer itself; the spectral/polar lineage the current ANVIL descends from |
| [`cifar10-airbench`](https://github.com/KellerJordan/cifar10-airbench) | Provenance of Muon practices (Nesterov-after-orthogonalization, quintic NS, bf16 NS) |
| [`research-airbench`](https://github.com/KellerJordan/research-airbench), `elastic-airbench`, `hlb-CIFAR10` | The speedrun methodology family: small fixed benchmark, aggressive ablation, record chasing |
| [`nanoGPT`](https://github.com/KellerJordan/nanoGPT), `llm.c`, `flash-attention` | Base trainer/attention lineage |
| [`negative-self-influence`](https://github.com/KellerJordan/negative-self-influence) | "neural networks don't minimize loss [caution: probably due to batchnorm]" — the closest sibling to our negative-feedback/homeostasis peel |
| [`git-re-basin`](https://github.com/KellerJordan/git-re-basin) | Permutation-symmetry merging — the same gauge-symmetry family as Cathedral/dyadic gauge and the ReLU² symmetry-teleportation PR |
| `top-sgd`, `Exponentiated-Gradient-PyTorch` | Optimizer-geometry siblings (spectral/norm constraints) |
| `trak`, `REPAIR`, `Evaluate-CrossMax-Ensemble`, `BatchNorm-adaptation-behavior` | Attribution, renormalization, evaluation-methodology siblings |

---

## 2. Bare-operator anatomy (Law 5, Stage A)

Every label is stripped. "Speedrun instance" is what the code does; "bare operator" is the domain-free mathematics.

### (a) Spectral optimizer geometry

| Speedrun instance (code) | Bare operator |
|---|---|
| Muon → Polar Express → ANVIL cascade (`anvil.py:36-144`) | Iterated polynomial map on the Gram matrix: `A = XᵀX` (or `XXᵀ`), `X ← aX + X(bA + cA²)`. On singular values this is the scalar flow `σ ← σ(a + bσ² + cσ⁴)`, six times, after Frobenius normalization `X/(1.05‖X‖_F + 1e-6)`. Goal: drive every `σ` to ≈1 (polar factor `UVᵀ`). |
| Twin-rail momentum (`anvil.py:58-75`) | Two-pole, one-zero linear filter on the gradient: fast EMA `β=0.85`, slow EMA `β=0.98`, blend `0.4385` after step 514, then Nesterov lookahead `g ← (1−m)g + m·blend`. |
| NorMuon lane equalizer (`anvil.py:769-784`) | Factored diagonal preconditioner: per-lane (row or column) EMA of mean-square update, gain `1/√EMA`, then a global rescale that restores the pre-equalization Frobenius norm. |
| Cautious weight decay (`anvil.py:747-767`) | Sign-gated multiplicative shrinkage: `p ← p − p·[sign(gate)·sign(p) ≥ 0]·wd·lr − u·lr`, with the gate taken from the slow rail. |
| Mantissa tracking (`anvil.py:747-767`) | Compensated bf16 update: split fp32 into bf16 high + uint16 low, update in fp32, round back (error-feedback). |
| Per-matrix LR (`anvil.py:326-342`) | Shape-dependent step size `√(max(1, rows/cols))` times a per-matrix multiplier (2× on `c_proj`, 0 on frozen matrices). |
| Adam for embed/head/scalars/gates (`anvil.py:687-731`) | Bias-corrected diagonal second-moment preconditioner, with cautious decay; applied every other step. |
| Row-sparse n-gram Adam (`ngram_table.py`, `perf/kernels/ngram_adam.py`) | `β₁ = 0`, one fp32 second moment per row (row-mean square gradient), lazy `β₂` decay on untouched rows, period-4 cadence. |

### (b) Residual-stream shortcutting and value injection

| Speedrun instance (code) | Bare operator |
|---|---|
| U-net skips, MUDD dense connections (`gpt.py:368-427, 758-772`) | Data-dependent low-rank mixing over cached activations: `x ← Σ_k μ_k(x)·x_k`, with `μ` from a 64-dim GELU MLP and per-channel-group deltas. Rank = number of sources; block-diagonal in channel groups. |
| `x0` / bigram injection (`gpt.py:490-496`) | Add a fixed source vector back into the residual stream at several depths, each with a learned per-token scalar gate. |
| Value embeddings + gates (`gpt.py:687-694`) | Add an embedding plane to attention values, gated by `2σ(W·[norm(x); ve])` per head. |
| Smear (`gpt.py:612-615`) | Causal one-step linear recurrence: `x_t ← x_t + σ(smear_gate(x_{t-1}[:12]))·λ·x_{t-1}`. |
| Residual/post lambdas (`gpt.py:341-366`) | Per-sublayer scalar contraction/expansion of the residual stream (`1.1^{1/2}` per sublayer, learned post-scale). |
| Paired-head attention (`attention.py:204-215`) | Interleave two copies of the stream so adjacent heads' queries attend to each other's keys: a permutation of the head axis that doubles sequence length and halves the window. |
| XSA (`attention.py:222-228`) | Oblique projection: `y ← y − tanh(α)·(⟨y,v⟩/(‖v‖²+ε))·v`; remove the value-direction component with a learned fraction. |

### (c) Activation and normalization geometry

| Speedrun instance (code) | Bare operator |
|---|---|
| ReLU² MLP (`gpt.py:127-129, 498-503`) | Positive-homogeneous degree-2 activation: `φ(z) = max(z,0)²`, `φ'(z) = 2 max(z,0)`, `φ''(z) = 2·H(z)`. Jacobian `J = W_down · diag(2 relu(pre)) · W_up` with a **positive-semidefinite** diagonal. |
| RMSNorm (`layers.py:9-10`) | Scale-invariant normalization by root mean square. |
| QK-norm + half-truncate RoPE (`attention.py:42-117`) | Normalize queries/keys per head; rotate only 64 of 128 dims with 32 shared geometric frequencies; YaRN interpolates frequencies by window ratio with a clamped ramp. |
| Logit softcap (`gpt.py:810`) | Bounded monotone squash `23·σ((logits+5)/7.5)` (smooth clamp with offset and gain). |
| Zero-init projections (`layers.py:34`, `gpt.py:295`) | Initialize the output map to zero: the sublayer starts as an exact zero function and is "born" during training. |
| Tied then untied embed/head (`anvil.py:499-527`) | Weight sharing with a transpose-add gradient aggregation, then a state-transfer untie. |
| MTP + prefix losses (`gpt.py:776-817`) | Add auxiliary next-tokens/prefix-token cross-entropies with scheduled weights. |
| Sampled softmax (`sampled_softmax.py`) | Replace the partition function by one over a shared candidate set `C` (all microbatch targets + stride-permutation negatives), anneal `P` up to the full vocabulary. Biased but lower-variance early. |
| Canonical token mask (`canonical_mask.py`) | Restrict the validation softmax to tokenizer-reachable continuations. |
| Hashed n-gram embedding (`ngram_table.py:97-118`) | Feature hashing `h(x) = (⊕ m_i x_i) mod (V/2)` with a ±1 sign sketch `s(x) = (⊕ m'_i x_i) & 8191`; embedding `T[h]·S[s]`. |

### (d) Precision and systems kernels

| Speedrun instance (code) | Bare operator |
|---|---|
| FP8 with delayed amax (`gpt.py:877-929`, `perf/kernels/mlp.py`) | Affine block quantization `q = round(x/s)`, `s = amax_prev·headroom/q_max`; e4m3 for weights/activations, e5m2 for gradients; static activation scale; exact scale for the first 16 calls; per-tile atomic amax; error-feedback through the delayed scale. |
| Boundary-layer protection (`gpt.py`, `layers.py`) | Keep the head/embed masters and all scalar/lambda parameters in bf16/fp32; only projection banks get FP8 copies. |
| Sliding-window / FlexAttention / patched FA3 (`attention.py:19-39`) | Block-sparse causal attention with a long/short window schedule; kernel-level varlen packing. |
| CUDA-graph capture (`train_gpt.py:52-56, 202-282`) | Freeze the dataflow graph and replay it; removes launch overhead. |
| Batch/sequence/window schedules (`config.py`, `schedule.py`) | Non-stationary optimization: batch 8→16→24→20→8, seq 896→2048→3072, window (1,3)→(6,13), LR cooldown to a 0.30 floor, YaRN re-tuning at each window change. |

---

## 3. SOP-19 Turn-0 interposition

The interposer was run on the domain-stripped abstract (full text in the JSON). Result: **2/7 pillars hit**, `rag_available = true`.

| Pillar | Verdict | Matched bare primitives |
|---|---|---|
| Architecture & Silicon | **HIT** (score 3) | `fast_transform_fourier_hadamard` (spectral), `recurrent_loop_state_transport` (multi-token), `hardware_memory_sparsity` (CUDA) |
| Optimization & Quantization | **HIT** (score 2) | `discrete_sign_pruning_mask` (low-rank, sparse) |
| Pure Math & Formal | miss | none in this abstract (the polar/Gram mathematics is there, but the keyword gate is not) |
| Bio & Connectome | miss | none |
| Physical Engineering | miss | none |
| Verification Swarm | miss | none |
| Historical Heritage | miss | none |

Direct RAG interpose hits returned by the 880-node archive: `astra:findings_astra_w5o_sparse_obs_certs_dec11` (sparse-observation certificates), `astra:findings_astra_w6k_optimizer_conditioning_certs_dec11` (**optimizer conditioning certificates**), `track-s108-tokenizer-looping-bridge`, `track-s104-kronecker-factored-embeddings-and-triple-gate`, `astra:findings_astra_convergence_why_extranumeric_dec12` (SOP-27 convergence atlas), `track-s164-fourier-mux-holosphere-v5`, `track-s79-2dsd-multipole-dense-sparse-laws`, `track-s259-wall-breaker-continuum`.

**Law-5 reading.** The two genuine exact-operator hits are (i) **spectral polynomial flows / Gram-matrix whitening** ↔ our `HoloSphere`/FWHT-Monarch spectral family and `SiliQuant`'s Hadamard/group-ball operators, and (ii) **low-rank adaptive preconditioning + sparse row updates** ↔ our `Weft`/`SiliQuant` block-quantization and sparse-update family. The misses are honest: this portal carries no bio, heritage, or formal-proof operator. The strongest archive lead is `optimizer_conditioning_certs`: the ANVIL operator is exactly a conditioning certificate made executable.

---

## 4. SOP-27 Why-Peel (SOP-25 × SOP-27)

### 4.1 Decomposing the speedrun curve into bare operators

Four fronts, with the record jumps that name each:

**(a) Spectral optimizer geometry** (record 3, 24.9 min → record 92). The sequence is: momentum + polar factor (`UVᵀ`) → tuned quintic NS → minimax quintic maps (Polar Express) → per-lane variance equalization (NorMuon) → sign-gated decay → block-diagonal (paired-head) orthogonalization → ANVIL's six-map cascade + twin-rail + equalizer + mantissa. The **bare invariant** across all versions is: *a gradient is passed through a linear time filter, then a spectral map that pushes all singular values to one, then a diagonal variance equalizer, then a sign-gated shrinkage.* Why it works: the polar map makes the update norm equal to the gradient's *scale-free* direction, so the effective step is bounded by the spectral norm and insensitive to the gradient's magnitude; the equalizer then redistributes energy across lanes; the cautious decay removes only components that agree with the slow rail. This is steepest descent in the spectral norm, smoothed.

**(b) Residual-stream shortcutting and value injection** (records 9, 11, 14–17, 34, 55, 73, 77, 81, 85). The bare invariant: *add fixed source vectors back into the stream at several depths, with learned per-token scalar or low-rank gates, and let the residual stream have a learned contraction per sublayer.* Why: a depth-wide residual path is a linear recurrence `x_{l+1} = A_l x_l + B_l u_l`; re-injecting early states and gating them gives the network a direct low-rank control path that bypasses layers, shortening the effective depth and gradient path. MUDD generalizes this from a fixed pattern to a data-dependent mixing matrix. This is exactly a dynamic hyper-connection.

**(c) Activation and normalization geometry** (records 5, 18, 54, 58, 62, 82, 83, 88, 91). Bare invariant: *replace the gated linear unit by a positive-homogeneous sparse activation; normalize Q/K; bound the logits; initialize output maps at zero; hash high-order token features into a signed table.* Why: ReLU² has a PSD diagonal Jacobian, QK-norm removes attention logit scale drift, softcap bounds the loss gradient, zero-init makes each sublayer start as an exact zero map so early training is a sum of independently-born terms.

**(d) Precision and systems kernels** (records 10, 12, 19, 29, 84, 89, 90, 92). Bare invariant: *keep a full-precision master, quantize the hot path with per-tensor/static scales and delayed amax histories, protect boundary tensors, and overlap/fuse every memory movement.* Why: affine FP8 quantization error is proportional to the scale times the rounding unit; delayed amax makes the scale a one-step predictor; per-tile amax reduces the effective block size; CUDA graphs remove launch variance.

### 4.2 Convergence A — ReLU² vs SwiGLU and negative Attn–MLP opposition

**Our measured facts (W5-A → W12-A).** In pretrained SwiGLU models the MLP writes *against* the fresh attention write. The mean per-token gain is −0.403 (Qwen2.5-0.5B, 99.7% negative tokens), −0.234 (SmolLM2-360M, 93.1%), −0.023 (Hone-Muon-125M, 92.8%) — a **17×** gentler opposition in the Muon-lineage model. The **Value branch** `W_down diag(silu(W_gate u)) W_up` carries **94.6% / 85.9% / 79.5%** of the negative-feedback Jacobian (gate switch 5–21%; Value gain negative in 45/46 calls). Residual energy in the top-1 direction is **99.74% / 99.78%** in the AdamW models but **11.04%** in Hone-Muon; 77–84% of the opposition nevertheless lives in the top-16-orthogonal tail. In W12-A, the single MLP layer `h23` (of 28) produces the largest nonlinear birth jump (+0.201 / +0.212 nats for B/I).

**The speedrun's exact side.** `ReLU²` MLP: `m = W_down·relu(W_up u)²`. Its Jacobian is `J = W_down · D · W_up`, `D = 2·diag(relu(pre)) ⪰ 0`. SwiGLU's is `J = W_down · diag(silu(W_gate u)) · W_up` with `silu` sign-indefinite (`silu(z) < 0` for `z < −1.278`).

**The deduction.** For any vector `u`, `uᵀJu = Σ_i D_ii (w_down,i·u)(w_up,i·u)`. With `D ⪰ 0`, a negative value requires the bilinear form `(W_down, W_up)` to be *non-normal*: if `W_down = W_upᵀ` then `J = W_upᵀ D W_up ⪰ 0` and negative feedback is impossible. With SwiGLU, `D` itself is indefinite, so negative feedback can arise from the *gate switch alone*, even with symmetric weights. **ReLU² removes the gate-switch source of indefiniteness entirely; any remaining negative Attn–MLP feedback must be a commutator/non-normality effect of `W_down D W_up`.** This is a sharp, falsifiable dichotomy, and it explains why our SwiGLU Value-branch decomposition found such a large gate-carried share: the sign of `silu` is the only place a scalar damper can come from.

**Where `modded-nanogpt`'s other choices enter:**
- **Zero-init `c_proj` (`W_down = 0` at init):** at step 0, `J = 0`. The opposition cannot be a static property of the initial weights; it must be *built*. This is a clean test of whether our "waiting linear operator" is trained or architectural.
- **Muon/ANVIL polar updates:** `W_down` and `W_up` keep near-unit spectra, so the growth of `J` is carried by *alignment* (D's active set and the relative orientation of `W_down`, `W_up`), not by outlier singular values. Predict: no dominant top-1 residual pillar, consistent with Hone-Muon's 11.04%.
- **U-net skips / `x0` / value embeddings / MUDD:** these give the MLP alternative inputs, so the "fresh attention write" is a smaller fraction of the MLP input. Predict: the matched-specificity gap for the attention write is *smaller* than in a plain residual model at matched depth.
- **`h23` birth:** in an 11-layer model the ignition layer should be identifiable; zero-init and ReLU² should make the birth *sharper* (fewer layers carrying nonlinearity) than in a 28-layer SwiGLU model.

**Status:** the PSD-gate deduction is T4 (proved under stated hypotheses). The claim that it *reduces measured opposition* is FALSE_BEDROCK_SUSPECT until experiment E1 below. The claim that Muon-lineage optimizers remove the outlier pillar is T1–T3-supported in our three-model panel but not universal.

### 4.3 Convergence B — Muon polar orthogonalization and quantization / `lxe`

**Our measured facts (W7-A/W7-B).** On a 4-cell {AdamW, Muon}×{standard, shell} panel at V=512, d=64, L=4, 2 seeds, 200 updates, full 4-bit PTQ KL: AdamW_std 0.00664, AdamW_shell 0.00689, Muon_std 0.00941, **Muon_shell 0.01439**. Hadamard rotation on Muon_shell: **0.01441 vs 0.01439 (≈0)**. Group-16: **0.00919 (−36.1%)**. Cathedral5 (5 bits on L0/L3, head 4 bits): **0.00986 (−31.5%)**; Muon_std Cathedral5 **0.00555 (−41.0%)**. Halving Muon's LR: 0.00471 KL but **−12.19 pp clean accuracy**. So rotation is blind on polar-orthogonalized weights, while grouping granularity and endpoint protection work.

**The speedrun's exact side.** ANVIL's cascade is *six* quintic maps after Frobenius normalization, flatter-spectrum than 5-step Newton–Schulz. The hot path is FP8 e4m3 with per-tensor delayed scales; boundary tensors (embed, head master, scalars) stay bf16/fp32. Embed/head/value-embeds/ngram rows are Adam, not ANVIL.

**The deduction.** An orthogonal rotation `R` preserves singular values (`W R` has the same spectrum). If the PTQ penalty under row-absmax is controlled by directional/singular-value outliers, then a perfectly flat spectrum leaves rotation nothing to smear. That is exactly our measurement (0.01441 vs 0.01439). Group quantization attacks a different variable: the *granularity of the scale*, independent of direction. Endpoint protection attacks a third: the *precision of specific tensors*. The speedrun's FP8 path is a per-tensor scale (coarse granularity) plus protected boundary tensors (Cathedral-like), plus delayed amax (a temporal predictor of the scale).

**Falsifiable predictions:**
1. Applying Hadamard to ANVIL-orthogonalized projection banks should give ≤1% KL change; group-16 and Cathedral should still give ≥20–30% at 4 bits.
2. At FP8 (8-bit), group-16's gain should shrink relative to 4-bit, because e4m3's relative error is already ~2⁻⁴ and the dynamic range of near-orthogonal weights is small; if it stays >20%, granularity dominates at every width.
3. The optimizer split predicts sensitivity: Adam-side tensors (embed, head, value embeds, n-gram rows) are *not* polar-flattened and should benefit from rotation/grouping more than ANVIL banks.
4. A spectral-reweighted update (open PR #430 re-injects singular-value structure) should *re-open* rotation gains if the spectrum is the mechanism; this is a direct test available from the PR branch.

**Caveat (T4):** our Muon panel found *worse* PTQ KL for Muon despite its flatter spectrum. "Rotation is blind" does not imply "Muon weights quantize well". The remaining error lives in the entry-wise/non-Gaussian structure that the polar map does not remove. This is the honest boundary and it is exactly where grouping (group-16) wins.

### 4.4 T1–T4 ledger

SOP-27's sieve: **T1** capacity/implementation, **T2** coordinate/representation change, **T3** inversion/negative control, **T4** deduction under stated hypotheses.

| Claim | T1 | T2 | T3 | T4 verdict |
|---|---|---|---|---|
| ANVIL = twin-rail linear filter → Frobenius-normalized six-map quintic flow on the Gram spectrum → per-lane equalizer → sign-gated decay → compensated bf16 update | code read line-exact (`anvil.py:36-144, 736-801`) | singular-value flow `σ←σ(a+bσ²+cσ⁴)` is an exact re-expression | record-folder ablations (26 removal legs) are the author's controls; not rerun here | **CERTIFIED_BEDROCK** as an operator description; optimality **OPEN_BOUNDARY** |
| ReLU²'s PSD diagonal removes the gate-switch source of negative Attn–MLP gain | Jacobian algebra exact | holds in any basis (trace/quadratic form) | needs matched {SwiGLU, ReLU²}×{AdamW, Muon} panel | **T4 deduction**; empirical reduction **FALSE_BEDROCK_SUSPECT** until E1 |
| Muon-lineage optimizers eliminate the top-1 residual outlier pillar | W6-B native replay checked | centering/removal of top-1 leaves opposition intact | wrong-prompt and permutation nulls | **T1–T3 supported** in a 3-model panel; not universal |
| Hadamard rotation is blind on polar-orthogonalized weights | W7-A harness checked | KL under 3 allocations | matched orthogonal edits; all 8 runs | **CERTIFIED finite-panel bedrock**; not a universal law |
| Group-16 / Cathedral beat rotation on Muon weights | same harness | same | all eight baseline runs improve | **CERTIFIED finite-panel** |
| Official record = 39.9 s, open frontier ≈ 27 s | README + Epoch CSV agree | seconds vs minutes conversion | non-monotone re-timing rows survive | **CHECKED HERE**; open PRs unverified |

### 4.5 Future-back inversion: five concrete falsifiable experiments

Each is small enough for CPU or one consumer GPU, and each has a Stage-1 kill gate.

**E1 · Gate-indefiniteness decomposition (SwiGLU vs ReLU²).** Matched tiny transformers {SwiGLU, ReLU²}×{AdamW, Muon}, V=512, d=64, L=4, 2 seeds, 200 updates (the W7-A harness). Measure the frozen Jacobian gain along the fresh attention write and split `J` into (i) the diagonal-gate term and (ii) the non-normal commutator term.
- Prediction: ReLU²'s gate-switch share is exactly 0; its total opposition is less negative than SwiGLU's; SwiGLU reproduces the 94.6%/85.9%/79.5% Value-branch share.
- **Stage-1 kill gate:** if ReLU²'s total gain is as negative or more negative than SwiGLU's, the "PSD gate removes a damper source" claim is dead → NO-TRANSFER. If ReLU² is negative but the commutator explains <20% of it, the decomposition is incomplete → NO-TRANSFER.

**E2 · ANVIL-cascade rotation blindness.** Take the existing W7-A checkpoints, apply the exact six `ANVIL_MAPS` cascade (pure PyTorch, Frobenius-normalized), then 4-bit PTQ under {Hadamard, group-16, Cathedral5}.
- Prediction: Hadamard change ≤1%; group-16 ≤ −30%; Cathedral5 ≤ −30%.
- **Stage-1 kill gate:** if Hadamard gain >5% on ANVIL-processed weights, "flat spectrum ⇒ rotation-blind" is falsified and the effect must be entry-wise, not spectral.

**E3 · Optimizer-split quantization sensitivity.** Three matrices at matched bytes: (i) ANVIL-orthogonalized random projection, (ii) AdamW-trained heavy-tailed embedding-like, (iii) row-sparse n-gram-like. Quantize each with the same three schemes; measure reconstruction and a small-model KL proxy.
- Prediction: (ii)/(iii) dominate the error and benefit from rotation/grouping; (i) benefits only from grouping.
- **Stage-1 kill gate:** if (i) dominates in both seeds, "orthogonalization ⇒ quantization robustness" is FALSE and we invert the law: orthogonalization *concentrates* error in residual entry structure.

**E4 · Mixture-of-fronts fit to the 92-record Epoch curve.** Fit the seconds series as one exponential versus a sum of exponential fronts with changepoints aligned to mechanism-labelled records (Muon/polar, shortcuts, precision/systems).
- Prediction: ≥3 fronts; post-2025 variance dominated by systems/precision rather than architecture.
- **Stage-1 kill gate:** if a single exponential fits 2025–2026 with ≤5% relative residual, the multi-front decomposition is unnecessary → NO-TRANSFER.

**E5 · ReLU² gauge symmetry as a quantization gauge.** The ReLU² MLP is invariant under `(W_up, W_down) → (c·W_up, c⁻²·W_down)` per neuron (degree-2 homogeneity); PR #434 calls the exploitation of this "symmetry teleportation". Test gauge-fixing (choose `c` to equalize input/output row norms, SmoothQuant-style) before 4-bit quantization on a ReLU² MLP.
- Prediction: gauge optimization reduces KL by >20%, unlike Hadamard's ≈0 on polar weights, because it changes the *per-row dynamic range* that absmax rounding sees.
- **Stage-1 kill gate:** if gauge gain <5%, the gauge is not the lever; report NO-TRANSFER.

### 4.6 Open-PR gaps and opportunities

- **No open PR asks the activation question at matched optimizer.** #434 exploits ReLU²'s symmetry but does not compare ReLU² against SwiGLU under a fixed budget. E1 fills this.
- **#430's spectral reweighting is a natural test of the rotation-blindness mechanism:** it deliberately re-introduces singular-value structure. If E2's spectral explanation is right, #430's weights should show nonzero Hadamard gain; if not, the mechanism is entry-wise.
- **#433's `PS3_64` two-pass polar** is a further flattening; it sharpens E2's prediction (even more rotation-blind).
- **#382's ANVIL2 stack** is the only open PR that keeps the record architecture and adds open-PR features; its 38.2 s claim is the cleanest open reproduction target.
- **#380/#381 hint-based runs** sit at a rules boundary: they reduce measured time by improving test-time input hints. They are valuable as an upper envelope but should not be quoted as architecture records.
- **No open PR targets the Adam-side tensors' quantization sensitivity**, despite the optimizer split being explicit in `training.py`. That is the obvious gap for `SiliQuant`-style grouping/endpoint work.

### 4.7 Reverse learnings for Moissanite-Labs and `lxe/inference-optimization`

1. **A scope qualification for the Hadamard entry:** our result does not contradict "Hadamard helps quantization"; it narrows it: *rotation is blind precisely on polar-orthogonalized weights*. The existing `hadamard-rotation-defeats-importance-weighting` technique should carry this scope note plus the measured 0.01441 vs 0.01439.
2. **Grouping and endpoint protection are optimizer-robust:** group-16 and Cathedral win on both AdamW and Muon. They belong in SiliQuant's default plan for any Muon-lineage checkpoint.
3. **Row-sparse `β₁=0` Adam with one second moment per row** (the n-gram table) is a genuinely novel memory operator for 65B-parameter embedding tables. It belongs in the lxe corpus as a state-compression technique.
4. **Sampled softmax with stride-permutation negatives** is a compute-allocation operator that preserves unbiased negative coverage without RNG; relevant to inference-time evaluation and to any distillation loss.
5. **Delayed-amax FP8 scaling with an exact-scale bootstrap** is a concrete kernel recipe (first 16 calls exact, then one-step-delayed amax with headroom, per-tile atomics) that fits `SiliKernels`.
6. **`git-re-basin` + ReLU² symmetry teleportation + Cathedral** are one operator family: gauge symmetry of a factorized map. Gauge-fixing before quantization is the shared next strike (E5).
7. **`negative-self-influence`** ("neural networks don't minimize loss") is the author-graph sibling of our negative-feedback peel: the same phenomenon from the training-dynamics side rather than the interpretability side.

---

## 5. Deliverables

| Deliverable | Path |
|---|---|
| This report | `scratch/lpi206_ml_campaign/REPORT_W13B_MODDED_NANOGPT_AND_SPEEDRUN.md` |
| SOP-19 JSON | `scratch/lpi206_ml_campaign/SOP19_MODDED_NANOGPT_INTERPOSE.json` |
| Receipt | `scratch/lpi206_ml_campaign/RECEIPT_W13B_MODDED_NANOGPT.md` |
| Portal cartography | `cartography/frontier_portals.md` (LPI-214 entry) |
| Clone (read-only) | `scratch/lpi206_ml_campaign/modded_nanogpt_repo` |
| Epoch CSV | `/tmp/opencode/epoch_nanogpt.csv` (ephemeral; URL recorded above) |
| PR lists | `/tmp/opencode/mn_open_prs.json`, `mn_merged_prs.json`, `mn_branches.txt`, `kj_repos.json` (ephemeral) |

No upstream write of any kind was made: no push, no PR, no comment, no issue.
