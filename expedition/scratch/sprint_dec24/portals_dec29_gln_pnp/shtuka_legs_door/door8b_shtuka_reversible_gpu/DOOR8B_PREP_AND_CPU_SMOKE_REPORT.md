# Door 8B · Reversible LogDet and SU(2) transport

**The harness is ready for a guarded GPU run. Stage 1 remains unproven.** Both CPU replays completed with finite results. The abbreviated learning run failed KG-4. KG-3 still requires measured CUDA throughput. The [CPU receipt](STAGE1_VERDICT.json) records `CPU_SMOKE_ONLY` and `stage1_pass=false`.

## What was verified

[Unlock 3](../NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md) motivated this synthetic benchmark. [Door 5B–C](../door5_axiomatic_forward/DOOR5_AXIOMATIC_SHTUKA_FIRST_REPORT.md) supplied the metric and event schedule. The [Door 3 report](../door3_compute_transfers/DOOR3_BARE_OPERATOR_COMPUTE_BREAKTHROUGHS.md) exists and identifies the frozen HoloSphere value path before output projection. Those results support the following limited claims.

* The free SPD LogDet optimum is A⁻¹. Cholesky whitening leaves an orthogonal frame. The covariance test transports that frame using the known scramble. Blind recovery of an unknown basis is outside scope.
* A common orthogonal tape preserves row Gram in whitened coordinates. Changing the order can preserve this invariant while changing the word. Every null tape changed the sorted product traces by at least 0.99997 in maximum norm.
* The 4× sparse event count follows from 256 active positions in 1,024 steps. The full scalar count also reflects block sparsity and calibration. Neither count establishes a hardware speedup.
* Independent banks preserve logits at birth. The first loss gradient enters the zero outgoing map. Its zero value blocks loss gradients to the incoming map until the next step. There is no normalization across banks, including during gradient clipping.

The [rational verifier](verify_door8b_cpu_exact.py) passed R4 in all three modes. The stdout SHA-256 was `d7d6bb658fb2ee2715b756267e50bb592d69f45e8d143435079dda29764289ec` each time. The verifier contains zero floating literals, float constructors or bare assertions. It checked Cayley and quaternion rotations, all 16 frame pairs, O and SL congruence, a wrong-metric witness, all 1,024 prefixes, exact reversal and the zero-shock identity. Exact Gram drift and reverse error were both zero.

## CPU evidence

The [runner](run_door8b_gpu_bench.py) executed twice against the final [seal](SHA256SUMS) with `--device cpu --smoke`. Both exits were 0. Each produced 100 stress records, 36 learning records, nine births and 65 gate comparisons. The two runs agreed byte for byte on stdout and on canonicalized JSON after excluding wall times and rates. See [verification output](VERIFICATION.txt) for digests, gradient checks, all 576 group products, rejection tests and resource fields. All observations were finite. CPU timings do not enter the speed gate.

| Kill gate | CPU diagnostic | Decisive observation |
|---|---|---|
| KG-1 | PASS | Worst candidate drift at 1,024 was 1.007 × 10⁻⁶. Minimum paired improvement over the mismatched gauge was 4.275 × 10⁶-fold. |
| KG-2 | PASS | Worst relative metric error was 1.732 × 10⁻⁶. Worst transported path error was 2.348 × 10⁻⁶. |
| KG-3 | UNMEASURED_CPU | At 1,024 the candidate and matched gauge each used 1,943,728 modeled scalar operations versus 70,320,128 dense, a 36.18× ratio. GPU timings remain null. |
| KG-4 | KILL | The candidate tied the Transformer once. None of the six candidate null hit counts equaled 24. |
| KG-5 | PASS | All nine expansions had zero loss and logit shock. Minimum first outgoing gradient norm per head was 0.15549. |

### Transport and calibration

Maximum relative Gram drift across five seeds, including all intervening prefixes, was as follows.

| L | Candidate | Dense RMSNorm | Matched gauge | Uncalibrated SU(2) | Order null |
|---:|---:|---:|---:|---:|---:|
| 64 | 3.43e-7 | 1.118 | 4.595 | 3.69e-7 | 3.45e-7 |
| 256 | 6.85e-7 | 2.437 | 4.595 | 6.68e-7 | 7.15e-7 |
| 1,024 | 1.01e-6 | 3.721 | 4.771 | 1.04e-6 | 1.09e-6 |
| 4,096 | 2.53e-6 | 4.066 | 5.079 | 2.36e-6 | 2.64e-6 |

Worst relative adjoint reversal error was 3.208 × 10⁻⁶. The uncalibrated arm also preserved Euclidean Gram. Metric recovery distinguishes the two arms. For an orthogonal scramble the identity metric is already self-equivariant, so KG-2 compares each arm to the transported optimum.

| Scramble | Relative metric | Relative path | Max absolute entry | Ordinary FP32 prior, relative metric | Ordinary FP32 prior, max absolute entry |
|---|---:|---:|---:|---:|---:|
| O(32) | 1.50e-7 | 1.86e-6 | 2.80e-7 | 1.97e-7 | 3.00e-7 |
| SL(32), condition 16 | 1.73e-6 | 2.35e-6 | 7.17e-6 | 3.17e-6 | 1.057e-5 |

During CPU development, ordinary FP32 formation of PᵀAP slightly missed 10⁻⁵ in one absolute-entry diagnostic. The final protocol also forms that same prior using compensated FP32 products and pairwise sums. Both versions use the same FP32 Cholesky solve. Both relative metric errors must clear KG-2. The compensated construction precedes the timed call, as do all other controlled inputs. The ordinary maximum remains visible in the receipt.

### Length extrapolation

The task uses the binary tetrahedral subgroup of SU(2). Inputs expose the group coordinates to all models. The candidate has an explicit multiplication bias. The candidate and causal RoPE Transformer each have 920 parameters. The 1,368-parameter sparse MLP matches the 112 scalar operations per internal node per head. CPU smoke used 12 updates at length 16. The sealed GPU schedule uses 256. Each cell below is a count out of 576. Exact null chance is 24.

| Seed | L | Candidate | Transformer | Sparse MLP | Candidate null |
|---:|---:|---:|---:|---:|---:|
| 811 | 256 | 28 | 21 | 25 | 20 |
| 811 | 1,024 | 31 | 31 | 18 | 26 |
| 823 | 256 | 96 | 18 | 26 | 22 |
| 823 | 1,024 | 33 | 16 | 27 | 28 |
| 827 | 256 | 75 | 26 | 22 | 19 |
| 827 | 1,024 | 49 | 31 | 27 | 25 |

The null crosses all 24 true products with all 24 independent replacement products. Every pair uses independently drawn prefixes. The literal chance gate is stringent. Sampling variation in a prefix-sensitive predictor can cause a kill. These counts alone do not establish leakage.

### Birth after update 12 of 16

Each policy expanded from four to eight heads with new feature RMS about 0.5. First incoming gradients were zero by the chain rule. The smallest second incoming bank gradient norm was 0.007068. Final held-out cross entropy favored differential LR over both controls on all three abbreviated seeds.

| Seed | Differential | Naive freeze | Single cosine |
|---:|---:|---:|---:|
| 811 | 2.8162 | 2.9113 | 2.9001 |
| 823 | 2.8753 | 2.9673 | 2.9560 |
| 827 | 2.6703 | 2.7855 | 2.7714 |

The full schedule expands after 120 of 160 updates. A claim about the late-cosine penalty requires the separate three-seed GPU comparison.

## Handoff

The [preregistration](PREREG_DOOR8B_STAGE1.md) fixes the guard command, resource ceilings, seeds, controls, chance rule, telemetry and decision procedure. The [layer](shtuka_logdet_su2_layer.py), runner, verifier and protocol are sealed. The SHA-256 of the manifest itself is `592dfb90ae6dc957f4a5a6356d60fddeb2a519044a8653990771559a20d48985`. The GPU receipt will be distinct at `gpu/STAGE1_VERDICT.json`.

Prep used the isolated aletheia-gpu interpreter with CUDA hidden, bytecode disabled and Hugging Face offline. No CUDA execution, board query, host guard invocation, Lean build, clone, repository edit or model download occurred. The external guard interface, actual board telemetry, VRAM below 2 GiB, elapsed time below eight minutes, CUDA speedup and full-training outcomes remain unverified. No real-model or quantized deployment inference follows from this smoke test.

# VERDICT: DOOR8B_PREREG_AND_CPU_SMOKE_READY_FOR_GPU
