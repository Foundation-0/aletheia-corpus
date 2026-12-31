# Bare-operator extraction and crossover hypotheses, M1 to M5

This file separates source-backed operators from reported claims and benchmark surrogates. `RAW` means directly present in the fetched source. `REPORTED` means a claim made by that source but not independently reproduced here. `SURROGATE` means an explicit model proposed for falsification, not a claim about the native system. `UNKNOWN` means the fetched public material does not specify the mechanism.

`T0/` below means the `raw_t0/` directory named in coordinator message seq 1. Other source paths are relative to `sprint_dec24/`.

## 1. Unified comparison

| ID | Bare operator and state | Read, write, and routing rule | Capacity and noise boundary | Evidence |
|---|---|---|---|---|
| M1 | Hash-addressed n-gram table. River stores a BF16 vector table, not explicit fact IDs. | Compress token IDs, form newest-first 2/3/4-token rolling XOR hashes, gather 24 rows per token per memory layer, project them, and add a smooth-gated value to four residual streams. | Each of the 24 lookups has its own prime-sized row partition. Collisions alias learned vectors. Token paraphrases change the hash; there is no native nearest-neighbor resolver. | `RAW`: `T0/hf_river_modeling_river1.py:129-247,601-657`; `T0/hf_river_engram.json`. |
| M2 | Native `.omem` is described only as portable latent memory compiled from documents and consulted by model layers. Low rank is not publicly specified. | Compile once, then consult during inference. No public read/write equation, rank, width, file schema, or layer router is available. | No native capacity or noise law can be extracted. The rank law below is a `SURROGATE` for testing only. | `RAW` for the high-level description, `UNKNOWN` for the mathematics: `T0/olverian_research.txt:9-16`. |
| M3 | Salience-pooled, channel-gated vectors projected by fixed orthonormal `W_0` and normalized to `S^255`. | Pool token states with learned salience, apply positive channel gains, project with `W_0`, normalize, and retrieve by vector similarity. The guide specifies training with InfoNCE and cosine alignment. | Orthonormal `W_0` alone preserves angles when gains are constant. Learned pooling and gains determine the effective metric. Public SpinorFlow code does not implement this cartridge. | Guide formula `RAW`, benchmark numbers `REPORTED`, public implementation `ABSENT`: `portals_dec27_eve/PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md:102-106`; `portal_lpi438_evaccorp_spinorflow/PORTAL_SPINORFLOW_DIGEST.md:71,118-143`. |
| M4 | Typed single-valued partial map `(subject, relation) -> object`, composed along ordered paths. | `WRITE` inserts or replaces, `RETRACT` deletes an existing key, `REJECT` and `ABSTAIN` do not change state. Reads follow one to four relations. The actual ledger has 32 slots and confidence-based eviction. | Discrete composition has no numerical drift while keys and IDs are correct. Missing keys, eviction, and wrong front-end IDs still break paths. The full kernels#103 reader also has learned parsing and action gates, so the whole system is not deterministic. | `RAW`: `codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness/graph_ledger.py:1-87`; `RAW_KERNELS_103.md`. |
| M5 | Noisy inner-product substrate. Ideal analog crossbars use conductance and current summation. River NVFP4/MXFP8 uses block-scaled finite code grids. | Analog: digital input -> DAC -> voltage inputs -> conductance VMM -> current summation -> ADC. NVFP4: quantize activations and weights, take the inner product of dequantized values, then apply global scales. | Analog source gives no thermal-noise equation or converter resolution. NVFP4 error must be enumerated on its actual nonuniform grid. A uniform-quantizer SNR formula does not describe NVFP4. | `RAW`: `T0/riyabisht_neuromorphic_full.txt:51-69,103-110`; `T0/hf_river_numerics_river1.py:167-341`. |

## 2. River-1-Base extraction

### 2.1 Configuration and reported scale

| Item | Exact value or rule | Evidence status |
|---|---|---|
| Total and active parameters | 2.66T total, 52.8B active non-embedding matmul parameters per token, stated 50.4x sparsity | `REPORTED` in `T0/hf_river_README.md` |
| Training and compute | 15.42T tokens, about 4.88e24 FLOPs, 57.3% MFU on 2,304 GB300 devices, about 1.38M GPU-hours and 7.5M dollars | `REPORTED` in dossier section 3; not reproduced |
| Layers and width | 62 layers, hidden size 8,192; 46 local sliding-window layers and 16 global projected-MLA layers | `RAW`: `T0/hf_river_config.json`; `T0/hf_river_README.md` |
| Context and vocabulary | 1,048,576 positions; vocabulary 128,256; BOS 128000, EOS/PAD 128001 | `RAW`: config |
| Local attention | 64 query heads, 16 KV heads, head dimension 128, window 2048, adjacent-pair partial RoPE with rotary dimension 64 and theta 10000 | `RAW`: config and README |
| Global attention | Projected MLA, latent dimension 512, 64 query heads, 32 projected KV heads, head dimension 128, NoPE, clipped SSMax | `RAW`: config and README. Config also contains `global_kv_heads=8` and `global_mla_kv_heads=32`; these are distinct fields. |
| SSMax clip | `max(1, ((1 + (p+1)/2048)/3)^0.1)` | `RAW`: README architecture table |
| Attention details | QK RMSNorm epsilon 1e-6, `qk_mult=1.3`, exclusive-self-attention epsilon 1e-6, per-head `2*sigmoid` gate | `RAW`: config and README |
| Short convolutions | Four-tap document-causal depthwise convolutions on local K, global MLA latent, attention output, and MLP output | `RAW`: README and model code |
| Normalization | Gated RMSNorm epsilon 1e-5, rank 128, at embedding, attention, MLP, and readout | `RAW`: config and README |
| Residual | Four-stream DS-mHC, 20 Sinkhorn iterations, simplex pre-processing, post softcap 3.0, MHCT epsilon 1e-6 | `RAW`: config and README |
| Checkpoint | 254 safetensors shards, 4,957.64 GiB or 5.32 TB, BF16 weights with listed FP32 exceptions | `REPORTED` in README; no weights downloaded |

### 2.2 Latent MoE routing

For normalized hidden state `h`, router matrix `W_r`, and bias `b`:

```text
logits = h W_r
biased = logits + b
ids = stable_descending_argsort(biased)[0:16]
w_i = sigmoid(logits[ids_i])
alpha_i = w_i * 2.5 / (sum_j w_j + 1e-9)
latent = RMSNorm(h W_latent_down)
y = (sum_i alpha_i Expert_i(latent)) W_latent_up
```

The bias affects expert selection only. The combine weights use the unbiased logits. There are 1,536 routed experts with latent width 4,096 and intermediate width 2,048. Two shared experts with intermediate width 4,096 are added to the routed result on non-dense layers. Layer 0 uses an FP32 router; router biases are FP32. Sources: `T0/hf_river_modeling_river1.py:1022-1128,1140-1245`; `T0/hf_river_config.json`.

### 2.3 M1 Engram addressing, exact form

Let `c_t = token_map[token_t]`. The map has 128,256 entries, 79,750 distinct compressed IDs, and range 0 to 79,749. Padding uses compressed ID 79,495 and token ID 128,001. N-grams are newest first and are padded at sequence and document boundaries.

For memory layer `ell`, multipliers `m[0..3]`, and order `s = 1,2,3`:

```text
R[0] = c_t * m[0]
R[s] = R[s-1] XOR (gram[t,s] * m[s])
j = 8*(s-1) + h,  h = 0..7
address[t,s,h] = (R[s] mod prime[j]) + offset[j]
```

There are 24 lookups per token per memory layer: three orders times eight heads. The rolling XOR value is shared by all eight heads at a given order. Only the prime and offset are head-specific. Products are documented to remain below `2^63` for exact signed int64 arithmetic.

For both assets, `offset[j] = sum(prime[0:j])` and `sum(prime) = table_rows`. Thus the 24 lookups occupy contiguous, non-overlapping row partitions rather than sharing one flat modulo space.

| Layer | Rows | BF16 table bytes | Table GiB |
|---|---:|---:|---:|
| 1 | 733,337,300 | 234,667,936,000 | 218.551546 |
| 30 | 733,351,712 | 234,672,547,840 | 218.555841 |
| Combined | 1,466,689,012 | 469,340,483,840 | 437.107388 |

Sources: `T0/hf_river_modeling_river1.py:129-247`; `T0/hf_river_engram.json`; exact sums recomputed from the asset.

### 2.4 M1 Engram readout and gate

Each table has width 160. The 24 gathered vectors flatten to 3,840 values. `wkv` has shape `[3840, 40960]`, because `(streams+1)*hidden = 5*8192`; its BF16 storage is 314,572,800 bytes or 300 MiB. The projection splits into four keys of width 8,192 and one shared value of width 8,192, converted to FP32 for gating.

For stream `r`, with `d=8192`:

```text
inv_rms(v) = 1 / sqrt(mean(v^2) + 1e-6)
gains[r,n] = q[r,n] * k[r,n]
dot[r] = d^(-1/2) * inv_rms(x[r]) * inv_rms(key[r])
         * sum_n x[r,n] * gains[r,n] * key[r,n]
x[r] <- x[r] + gate(dot[r]) * value
```

The smooth gate is `sigmoid(dot / (dot^2 + 1e-6)^(1/4))`. Code evaluates it stably with `m=max(abs(dot),1e-3)`, `sd=dot/m`, `se=1e-3/m`, and `root=sqrt(m*sqrt(sd^2+se^2))`. The non-smooth alternative is `sigmoid(sign(dot)*sqrt(max(abs(dot),1e-6)))`. The result is cast back to the input dtype. Sources: `T0/hf_river_modeling_river1.py:601-657`; `T0/hf_river_numerics_river1.py:150-164`.

This is learned vector injection, not native symbolic ID retrieval. A benchmark that makes M1 return fact IDs is testing a wrapper around the hash operator, not the literal River readout. Incremental decoding caches the last three token IDs and document IDs for hashing. Host-DRAM table offload is a reported serving design.

### 2.5 M5 River numerical contract

The fetched config selects `fp8_gemms="dense_experts"`, dense and per-row NVFP4, native expert NVFP4, BF16 expert activations, BF16 MLA latent, smooth Engram gates, and no NVFP4 in the final sixth. With 62 layers, eligible NVFP4 layers are 0 through 50. Expert down projections remain MXFP8 because `expert_down_nvfp4=false`. Engram tables and projections remain BF16; `engram.wkv` has fan-in 3,840, not a multiple of 512.

MXFP8 uses 32-element blocks. For block maximum `a`, it chooses the smallest integer exponent `e` in `[-127,127]` with `a/2^e <= 448`, using `e=-127` for an all-zero block. The reconstructed value is:

```text
x_hat = E4M3_satfinite(x / 2^e) * 2^e
```

NVFP4 uses 16-element blocks, signed E2M1 values `{0, 0.5, 1, 1.5, 2, 3, 4, 6}`, E4M3 block scales, and an FP32 global scale. E2M1 rounds to nearest even with step 0.5 below magnitude 2, step 1 from 2 to 4, and step 2 from 4 to 6, saturating at magnitude 6.

For global maximum `a_max`:

```text
g = max(a_max / 2688, FLT_MIN),  2688 = 6*448
s = E4M3(grid * block_amax / g)
decoded = g*s
x_hat = decoded * E2M1(x / decoded),  when decoded > 0
```

Zero decoded blocks map to zero. Weights use grid `1/6`. Per-row activations evaluate grids `1/6` and `1/4` and choose `1/4` only when its block sum of squared reconstruction errors is strictly smaller; ties retain `1/6`. The linear operator multiplies the code-and-block-scale inner product by the activation and weight global scales. Sources: `T0/hf_river_numerics_river1.py:1-341`; `T0/hf_river_config.json`.

## 3. M2 Olverian B0 and the limit of the public evidence

The public page states 425M parameters, 270B pretraining tokens, native `.omem` latent memory, documents compiled once into portable memories, direct consultation by model layers, and local WebGPU execution. It reports 415.5 MiB INT8 weights, about 192 ms median TTFT at 72K tokens with precompiled memory, a 250K-token stress pass on a 16 GB Mac Mini M4, and 55 to 90+ tokens/s in a browser. Sources: `T0/olverian_research.txt:9-13,95`.

Reported reading results with no document tokens in the prompt are:

| Task | No memory | Foreign `.omem` | Correct `.omem` | Full-text prompt |
|---|---:|---:|---:|---:|
| SciQ-EN | 68.00% | 66.00% | 95.33% | 93.33% |
| Belebele-ES | 35.00% | 35.00% | 44.67% | 45.67% |
| BoolQ-EN | 61.33% | 58.67% | 62.67% | 65.67% |

The page also reports 100% zero role/prompt leakage on 200 blind items, 78.33% literal fact coverage, 63.33% counterfactual policy adherence, and 4/4 multi-turn anti-echo probes. It lists dense 20K+ token papers, competition math, and nested Python branch tracing as weak. The license is non-commercial and forbids redistribution and distillation of weights. These are external claims, not independently reproduced results.

No fetched Olverian source specifies that `.omem` is low rank. No rank, latent width, matrix factorization, compile equation, memory-file schema, layer-selection rule, or noise model is public in `T0/`. Therefore a native M2 crossover equation would be invented.

### M2 benchmark surrogate

For a controlled linear-identity task, let `Q=[q_1,...,q_N]` have orthonormal columns, with `N <= d`, and approximate the identity on their span by a matrix `A` with `rank(A) <= r`. Then:

```text
min_rank(A)<=r (1/N) ||A Q - Q||_F^2 = (N-r)_+ / N
```

The optimum retains `r` orthonormal directions and discards the rest. This is an exact rank approximation result under those assumptions. It is not a top-1 retrieval accuracy law and not evidence about `.omem`. Query noise `epsilon` contributes `A epsilon`; components in the discarded subspace cannot be recovered by whitening.

## 4. M3 orthonormal-salience cartridge

The guide defines centered states `u_i=s_i^(0)-mu_0` and detrended states `v_i=s_i^(K)-s_i^(slow)`. It pools them with `alpha_i=softmax(q_sal dot u_i+b_i)`, forms `x=[p_0_hat;p_K_hat]`, and computes:

```text
z = W_0 (g elementwise x)
k = z / ||z||  in S^255
g_d = exp(beta_group(d) + theta_d)
```

It states `3D+2=1,442` adapter parameters, fixed orthonormal `W_0`, InfoNCE temperature 0.06, cosine-alignment weight 2.5, 6.6 MB LSH RAM, 100% live 8K to 64K needle recall, and 93.8% unseen paraphrase recall. Those outcome numbers are `REPORTED`. The later public repository audit found zero `W_mem`, `.pbkc`, LSH, or salience implementations, so the cartridge is specification-only in that public code.

Let `G=diag(g)` and assume `W_0^T W_0=I`. For two inputs:

```text
k_x^T k_y = (x^T G^2 y) / (||G x|| ||G y||)
```

If `G` is constant, `W_0` cancels from every cosine and distance. Any paraphrase gain must therefore come from salience, channel gains, training, or the index, not from orthonormal projection alone.

For unit vectors, squared Euclidean distance is `2-2*cosine`. For `N` unit vectors in dimension `d`, the frame-potential bound gives:

```text
mean_{i != j} |<u_i,u_j>|^2 >= max(0,N-d) / (d*(N-1))
max_{i != j} |<u_i,u_j>|^2 >= the same bound
```

This is a bound on mean and maximum absolute coherence. It is not a top-1 error formula. For an actually measured coherence `mu`, additive query perturbation `delta=||epsilon||` gives the sufficient signed-inner-product condition `delta < (1-mu)/2`. A Welch lower bound on `mu` cannot be substituted into that sufficient condition. For nearest-neighbor Euclidean decoding, the exact sufficient condition is `delta < Delta/2`, where `Delta` is the actual minimum pairwise distance.

### Margin certificate used by the proposed braid

Let observed scores be `d_tilde_i=d_i+error_i`, with arbitrary independent errors bounded by `|error_i| <= b`. Accept the observed winner only when the runner-up gap `g` satisfies `g>2b`. Then every rival's true score is strictly larger, so the observed winner is the true unique winner. Reject ties and `g<=2b`; equality cannot certify uniqueness. With `b=0`, any strictly positive observed gap passes but provides no noise robustness. Gaussian errors are unbounded, so no finite universal `b` exists without accepting a failure probability.

For `C=sigma^2 I`, Mahalanobis distance is Euclidean distance divided by `sigma^2`. Rankings are unchanged and gaps only rescale. Whitening can change ranking only through anisotropy or a different metric, and only helps when that metric matches the actual error structure.

## 5. M4 deterministic typed graph core

The kernels#103 ledger implements `Edge=(subject, relation, object)` with three relation IDs and at most 32 keys. A key is `(subject,relation)`, so each key has one current object.

```text
WRITE:    replace an existing key, or insert a new key
RETRACT:  delete an existing key; return MISSING if absent
REJECT:   no state change
ABSTAIN:  no state change
INVALID:  no state change
```

At capacity, a new key weaker than the minimum stored confidence is refused. Otherwise the least-confident key is evicted, with insertion order breaking ties. Retraction uses key semantics and does not require the proposed object to match. A read composes the partial functions:

```text
read(s,[r_1,...,r_k]) = f_{r_k}( ... f_{r_1}(s) ... ),  1 <= k <= 4
f_r(s) = table.get((s,r), MISSING)
```

The raw ledger returns an empty answer and records the first broken link. The proposed braid strengthens this to fail closed on missing or ambiguous IDs. That strengthening is a design choice, not existing kernels#103 behavior.

The graph core performs `O(k)` lookups and has no floating-point drift. It cannot repair a wrong entity ID supplied by a learned front end. The full issue proposes graph-aware typed spans and a local transformer for write, retract, reject, and abstain decisions, so end-to-end determinism is false even though the ledger is deterministic.

For the requested noncommuting test, let `A=(0 1)` and `B=(1 2)` be index swaps. Words are applied left-to-right, matching the seq 8 panel. Then `AB` maps `[0,1,2]` to `[2,0,1]`, while `BA` maps it to `[1,2,0]`; in particular, state 0 follows `AB: 0->1->2` and `BA: 0->0->1`. Ordered graph composition distinguishes them exactly. A rightmost-first function-composition convention reverses these word labels, so benchmarks must state their convention.

## 6. M5 analog crossbar and noisy inner products

The Riyabisht source gives Ohm's law `I=V/R`, conductance `G=1/R`, and Kirchhoff current summation. With the common node held at 0 V:

```text
I_j = sum_i G_ij V_i
```

Programmable conductances represent weights and applied voltages represent inputs. Multiple columns produce a vector-matrix product. A negative weight uses two conductances and the difference of their currents:

```text
w_ij = G_ij^+ - G_ij^-
I_j = sum_i (G_ij^+ - G_ij^-) V_i
```

The source pipeline is `computer(digital) -> DAC -> DPE -> ADC -> peripherals`. Its example flattens a `3x3x64` filter to 576 inputs and 64 filters to a `576x64` matrix. A 128-row array needs five row groups and five partial sums per output. The stated 95% analog mappability is workload-specific operation counting, not an end-to-end energy or latency result. The physical-address and programming interface remain open in the source.

No fetched Riyabisht text specifies thermal-noise magnitude, DAC/ADC bits, conductance variance, or a noise equation. The following is therefore a `SURROGATE`:

```text
y_hat = Q_ADC( sum_i (w_i + dw_i)(Q_DAC(x_i)) + n )
```

For a matched differential pair, common-mode current noise cancels in the subtraction. Independent branch noises do not cancel: if each has variance `sigma^2`, their difference has variance `2*sigma^2`.

For a separate uniform `b`-bit quantizer on `[-A,A]`, step `Delta_q=2A/2^b`, and under the usual uniform quantization-error approximation:

```text
Var(q_error) = Delta_q^2/12
SQNR = 12 P_signal / Delta_q^2
```

A full-scale sine gives the familiar `6.02*b + 1.76 dB` approximation. This formula does not apply to nonuniform NVFP4 codes.

For any deterministic operand errors `e_x` and `e_w`, the inner-product error obeys the exact bound:

```text
Delta_y = sum_i (x_i e_w_i + w_i e_x_i + e_x_i e_w_i)
|Delta_y| <= ||x|| ||e_w|| + ||w|| ||e_x|| + ||e_x|| ||e_w||
```

This bound can be compared with a decision margin. NVFP4 benchmarks should also enumerate the actual code and scale grids rather than relying only on this bound.

If observation is `z=H y+n` with known positive-definite noise covariance `C`, whitening and matched filtering give:

```text
y_hat = (H^T C^-1 H)^-1 H^T C^-1 z
```

when the inverse exists. This cannot recover components in a null space or information destroyed by many-to-one quantization. Deconvolution must earn its cost against a no-whitening control.

## 7. Falsifiable benchmark hypotheses and kill gates

### Stress 1: capacity scaling

1. For `N` independent uniform addresses in one partition of `R` rows, the exact no-collision probability is `product_{i=0}^{N-1}(1-i/R)`, and the expected colliding-pair count is `N(N-1)/(2R)`. Report this per Engram order/head partition and for any full-tag wrapper separately.
2. M2 must reproduce `(N-r)_+/N` only in the stated orthonormal linear-identity surrogate. Any top-1 claim needs a separate measurement.
3. M3 must report the Welch coherence bound and actual top-1 accuracy as different quantities.
4. M4 should remain exact until a required key is missing or evicted. Context length alone must not reduce discrete path accuracy.

### Stress 2: perturbation and observer noise

5. Constant-gain `W_0` is a matched null: it must not change cosine rankings. Isotropic whitening must not change rankings after consistent margin units are used.
6. The M3 acceptance rule is `gap>2b`, with rejection at equality. Test arbitrary independent sign errors at the bound, not only Gaussian averages.
7. Differential signaling must cancel an injected common-mode component exactly. Independent branch noise must be reported separately.
8. NVFP4 tests must use the actual E2M1/E4M3/global-scale algorithm, including strict four-over-six tie behavior. Uniform `6.02*b+1.76` is an invalid NVFP4 predictor.

### Stress 3: ordered composition

9. With left-to-right words, M4 must distinguish `AB=[2,0,1]` from `BA=[1,2,0]` with zero arithmetic drift when all IDs are correct.
10. Soft vector superposition has no general exact-composition guarantee. Measure its drift rather than assuming it.
11. Graph composition cannot correct front-end ID errors. Report front-end accuracy, per-hop survival, missing-key aborts, and eviction separately. Any independent-error formula such as `(1-p)^k` is only a model, not a universal law.

### Stress 4: braided system

12. Test the seq 4 route: unique full-tag M1 hit returns an ID; otherwise M3 resolves once by the calibrated Mahalanobis score; accept only a unique gap `>2b`; then M4 follows ordered typed partial functions and fails closed. No recurrent fuzzy reads.
13. Compare every singleton, the full braid, and drop-one-stage ablations. Include `C=I`, shuffled tags, keys, queries and edge labels, duplicate and near-twin items, reversed calibration, damaged vectors, and noncommuting paths.
14. Use the same observations for every arm. Oracle IDs may appear only in a separately labeled upper bound.
15. Score strict marginal utility as `correct-wrong`, with abstain scoring zero and ties broken by lower cost. Kill M1 if it adds no accurate-hit gain or savings. Kill whitening if isotropic or uncalibrated controls match it. Kill M3 or M4 if dropping it does not reduce utility. Kill the braid if any singleton or matched null ties or beats it at matched cost.

## 8. Direct checks against peer messages seq 4 and seq 6

The seq 4 braid is consistent with the extracted operators after two labels are made explicit: native River M1 returns learned vectors rather than IDs, and fail-closed ambiguity handling is stronger than the raw kernels#103 ledger.

The seq 6 constraints are accepted with these boundaries: River heads do share rolling XOR values per order; `g>2b` is strict and equality is rejected; common-mode cancellation requires a matched differential pair; Welch is not a top-1 error law; and `(N-r)_+/N` requires the orthonormal linear-identity assumptions stated above. The proposed signed-noise covariance `diag(4,1/16,1/16)` matches independent sign errors with amplitudes `(2,1/4,1/4)`.
