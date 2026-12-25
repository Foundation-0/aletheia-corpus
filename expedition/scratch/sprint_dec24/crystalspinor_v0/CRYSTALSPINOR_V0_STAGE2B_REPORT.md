# CrystalSpinor-0 Stage-2B • PARTIAL

G1 FAIL · G2 FAIL · G3 FAIL · G4 FAIL · G5 FAIL · exit_control FAIL

E0 PASS · E1 PASS · E2 PASS · E3 PASS · E4 PASS · E5 PASS

RTX 3080 Laptop GPU • 15 runs • 18,000 updates • 147,456,000 training tokens • $0 cloud

L1 − RoPE averaged -0.04609 bpb at 256 and -0.98880 at 1024. L1’s prefix gap was -0.781 pp.

Three-seed means at K=4. λ averages T1–T3. OOR and nonfinite counts are sums. Gradient norms precede clipping.

| Arm | Steps | tok/s | 256 bpb | 1024 bpb | Δ1024 | R1 | Perm | Gap pp | T3 OOD | λ | OOR | NaN/Inf | Mean max ‖g‖ | Worst ‖g‖ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 1200 | 186,556 | 2.8548 | 2.8528 | -0.00197 | 5.99% | 6.77% | -0.781 | 39.71% | -0.8461 | 0 | 0 | 10.3 | 17.45 |
| L2 | 1200 | 208,501 | 2.9044 | 2.8926 | -0.01179 | 6.77% | 6.77% | +0.000 | 72.79% | -0.6253 | 0 | 0 | 16.89 | 22.68 |
| L3 | 1200 | 300,440 | 2.9009 | 3.8416 | +0.94074 | 12.89% | 7.94% | +4.948 | 35.29% | +0.0350 | 0 | 0 | 10.41 | 11.17 |
| L4 | 1200 | 183,667 | 2.7634 | 2.7684 | +0.00500 | 22.40% | 7.42% | +14.974 | 36.46% | -0.8297 | 0 | 0 | 6.972 | 8.976 |
| L5 | 1200 | 186,108 | 2.8730 | 2.8698 | -0.00316 | 6.25% | 6.51% | -0.260 | 64.45% | -0.9498 | 0 | 0 | 11.71 | 13.59 |

## Decision by seed

L1 beat RoPE at 1024 on all three seeds. At 256, seed 303 lost 0.1973 bpb, above both the 0.08 gate and 0.15 hard-failure threshold. All nine L1 task probes contracted. No L1 seed had a positive prefix gap. Raw L4 averaged 22.40% recall versus 7.42% after permutation, a +14.974 pp gap. The differences between trained arms do not isolate a causal effect of precession.

The largest L1 accuracy loss across registered precision comparisons was 1.172 pp. This exceeds the 0.5 pp threshold even with 0 saturated writes. The slowest training run took 53.56 s. Evaluation, setup, calibration and teardown together account for 494.25 s outside the timed training windows.

| Seed | G1 | G2 | G3 | G4 | G5 | exit_control | Hard failures |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | PASS | FAIL | FAIL | FAIL | FAIL | FAIL | recall |
| 202 | PASS | FAIL | FAIL | FAIL | FAIL | FAIL | recall, stability |
| 303 | FAIL | FAIL | FAIL | FAIL | FAIL | FAIL | bytes, recall |

The worker completed every training and evaluation row. The parent failed its mandatory teardown check. This makes the run PARTIAL under the inherited decision rule even though the measured recall, byte and depth results trigger hard failures. No promotion is warranted.

All seeds must pass each gate. A registered hard failure on a completed campaign yields FALSIFIED. The 1,200-update schedule alone does not establish statistical convergence. K denotes refinement depth. Lower bpb is better. Δ1024 is bpb at 1024 minus bpb at 256.

## Preflight and implementation

The three isolated CPU invocations produced identical JSON with CUDA hidden. All six E tests passed on CPU. The CPU scan oracle used 86 checks. The static check found zero bare assertions in the Stage-2B sources.

| Seed | L1 CPU | L1 GPU | L4 CPU | L4 GPU |
| --- | --- | --- | --- | --- |
| 101 | -0.589780 | -0.589781 | -1.036000 | -1.035976 |
| 202 | -1.022502 | -1.022491 | -1.003330 | -1.003329 |
| 303 | -0.507211 | -0.507206 | -1.073477 | -1.073507 |

Initial λ uses the T1 calibration probe, 16 windows of 256 bytes per seed. The largest CPU/GPU difference was 3.07e-05. Maximum GPU scan errors were 1.83e-06 for short cases and 2.8e-06 for 256/1024. The largest eager versus graph difference was 0.

The fixed T2 batch went from 2.89232 to 2.19584 nats in 20 updates. The final five averaged 2.25957 against ln(16) = 2.77259. Maximum gradient norm was 4.7846. Fresh-batch loss was 3.15091. The fixed-batch check measures optimization only.

The local convolution starts at [0, 0, ⅓, ⅔]. Each channel’s absolute tap sum is capped at one, including the independent [1, 0] key filter. Queries and values use unfiltered current inputs. CPU checks include exact lag alignment at a stream boundary. The mixer uses 0.35 sigmoid and precession uses 2 tanh(γ/2). The ideal unit-vector mixer has norm ≥ 1 − 0.35√3 before projection.

The Ewald gate bias starts at −2. Each head uses the same identity-initialized 48×48 residual projection, scaled by 0.8 and capped at norm 0.70 per triple before adding it to the normalized mixer. This leaves ≥0.30 before the second projection. The optional field contribution uses a factor of 1.5 selected on the initialization probe after unit gain missed contraction. Added deterministic modules preserve the baseline random stream.

With PCS held fixed and real delta reads, ‖∂loss/∂read‖ / ‖∂loss/∂workspace‖ was 0.65936, or 12.68× the numeric 0.052 reference. Field SNR and gradient gain are different quantities. This comparison cannot establish a 10× improvement in parameter gradients over Stage-2.

A separate like-for-like comparison uses the same Gaussian output gradient on the first L1 block, four packed T2 rows, training sample 1, and concatenated K/Q/V weight gradients before clipping. The actual gains are below 10×. Unrolled local and exit operations also agreed with their original PyTorch forms to within 4×10⁻⁷ relative norm on CPU for values, input gradients and weight gradients.

| Seed | Stage-2 K/Q/V norm | Stage-2B K/Q/V norm | Gradient ratio |
| --- | --- | --- | --- |
| 101 | 700.759 | 2291.037 | 3.269× |
| 202 | 749.414 | 2786.305 | 3.718× |
| 303 | 693.390 | 2347.046 | 3.385× |

| Arm | Parameters | vs RoPE |
| --- | --- | --- |
| L1 | 822,600 | +0.833% |
| L2 | 822,600 | +0.833% |
| L3 | 815,808 | +0.000% |
| L4 | 822,908 | +0.870% |
| L5 | 822,600 | +0.833% |

Every seed uses the same cached WikiText-2 split, with disjoint train, calibration and held-out text. Training is interleaved T1/T2/T3 with 400 updates each, batch and microbatch 32, T=256, eight T2 queries and eight T3 examples per row. Each seed’s five input digests agree. AdamW uses cosine decay from 0.003 and clipping at 1. Graph capture covers the forward and backward passes. The four-tap depthwise operation and the repeated L5 linear map are unrolled for compilation. Inference fuses arithmetic between audited stores.

## G1 · Byte prediction

The 256 held-out windows per length share starting bytes. The 256-token and 1024-token evaluations score 65,536 and 262,144 targets respectively. Windows may overlap. The two lengths score different numbers of bytes, so drift includes sampling effects. The G1 limit is +0.08 bpb at 256 and the required advantage at 1024 is at least 0.15 bpb.

| Seed | Arm | 256 | 1024 | Δ1024 | vs L3 at 256 | vs L3 at 1024 |
| --- | --- | --- | --- | --- | --- | --- |
| 101 | L1 | 2.84375 | 2.83908 | -0.00466 | -0.11805 | -1.34190 |
| 101 | L2 | 2.89466 | 2.88057 | -0.01409 | -0.06713 | -1.30041 |
| 101 | L3 | 2.96179 | 4.18098 | +1.21919 | +0.00000 | +0.00000 |
| 101 | L4 | 2.74826 | 2.74957 | +0.00130 | -0.21353 | -1.43141 |
| 101 | L5 | 2.83607 | 2.82696 | -0.00911 | -0.12572 | -1.35402 |
| 202 | L1 | 2.80114 | 2.80736 | +0.00622 | -0.21748 | -0.67691 |
| 202 | L2 | 2.92544 | 2.92067 | -0.00477 | -0.09318 | -0.56360 |
| 202 | L3 | 3.01862 | 3.48427 | +0.46565 | +0.00000 | +0.00000 |
| 202 | L4 | 2.75196 | 2.76518 | +0.01322 | -0.26666 | -0.71909 |
| 202 | L5 | 2.85862 | 2.86711 | +0.00849 | -0.16000 | -0.61716 |
| 303 | L1 | 2.91942 | 2.91195 | -0.00747 | +0.19725 | -0.94760 |
| 303 | L2 | 2.89297 | 2.87647 | -0.01650 | +0.17081 | -0.98307 |
| 303 | L3 | 2.72217 | 3.85954 | +1.13738 | +0.00000 | +0.00000 |
| 303 | L4 | 2.78983 | 2.79031 | +0.00048 | +0.06766 | -1.06923 |
| 303 | L5 | 2.92425 | 2.91539 | -0.00886 | +0.20208 | -0.94416 |

## G2 · Perturbation recovery

After four refinements a 0.01-radian kick is propagated four more steps. The transformer uses an additive kick. λ = log(d₄/d₀)/4 and recovery = 100(1 − d₄/d₀). Negative recovery means expansion. The 256 held-out probes per task use lengths 256, 256 and 32. All main rows use raw weights and L4 uses α scale 1 and dt 0.5.

| Seed | Arm | λ T1 | λ T2 | λ T3 | Kick T1 % | Kick T2 % | Kick T3 % |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | L1 | -0.70810 | -1.44029 | -1.21243 | +94.113 | +99.685 | +99.217 |
| 101 | L2 | -0.25278 | -0.55574 | -0.50755 | +63.619 | +89.171 | +86.869 |
| 101 | L3 | +0.05018 | +0.00562 | +0.04370 | -22.228 | -2.273 | -19.103 |
| 101 | L4 | -0.57441 | -1.03381 | -1.19664 | +89.950 | +98.400 | +99.166 |
| 101 | L5 | -0.76375 | -1.06545 | -0.81753 | +95.288 | +98.590 | +96.200 |
| 202 | L1 | -0.63860 | -1.00291 | -0.49902 | +92.226 | +98.190 | +86.414 |
| 202 | L2 | -0.77163 | -0.98106 | -0.41384 | +95.434 | +98.024 | +80.897 |
| 202 | L3 | +0.02588 | +0.01163 | +0.05536 | -10.906 | -4.764 | -24.787 |
| 202 | L4 | -0.47780 | -0.77001 | -1.03344 | +85.210 | +95.404 | +98.398 |
| 202 | L5 | -0.83908 | -0.78873 | -1.01804 | +96.514 | +95.736 | +98.296 |
| 303 | L1 | -0.84581 | -0.91006 | -0.35798 | +96.606 | +97.375 | +76.115 |
| 303 | L2 | -0.69387 | -1.14540 | -0.30606 | +93.768 | +98.976 | +70.602 |
| 303 | L3 | +0.05618 | +0.00393 | +0.06222 | -25.195 | -1.584 | -28.260 |
| 303 | L4 | -0.51277 | -1.19750 | -0.67060 | +87.141 | +99.169 | +93.160 |
| 303 | L5 | -0.80274 | -1.40017 | -1.05256 | +95.968 | +99.630 | +98.516 |

Raw L4 matched 1/9 and 1/9. Post-hoc L4 matched 2/9 and 1/9 at 0.05 and 0.02 respectively, requiring both λ < 0.

Each G2 sweep uses a fresh L4 copy after raw evaluation. With γ=0 only α scale × dt is identifiable, so duplicate products share one calibration probe. Fits use 16 records per task and held-out hits use 256. Restoration was bit-exact. G2 requires three matches per seed, finite 2.5× dt stress, and a calibrated advantage of 5 pp at T3 K12 or 0.03 bpb at 1024.

| Seed | Task | α scale | dt | L1 λ | L4 raw λ | L4 fit λ held out | Raw abs Δ | Fit abs Δ | Fit kick % | ≤.05 | ≤.02 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | T1 | 0.06250 | 0.25 | -0.70810 | -0.57441 | -0.63670 | 0.13369 | 0.07140 | +92.167 | False | False |
| 101 | T2 | 0.22607 | 0.5 | -1.44029 | -1.03381 | -1.44329 | 0.40647 | 0.00300 | +99.689 | True | True |
| 101 | T3 | 0.73633 | 0.5 | -1.21243 | -1.19664 | -1.18907 | 0.01580 | 0.02337 | +99.140 | True | False |
| 202 | T1 | 1.00000 | 0.5 | -0.63860 | -0.47780 | -0.47780 | 0.16080 | 0.16080 | +85.210 | False | False |
| 202 | T2 | 0.17773 | 0.5 | -1.00291 | -0.77001 | -0.92538 | 0.23290 | 0.07753 | +97.531 | False | False |
| 202 | T3 | 8.00000 | 2.0 | -0.49902 | -1.03344 | -1.01452 | 0.53442 | 0.51549 | +98.272 | False | False |
| 303 | T1 | 0.25000 | 0.5 | -0.84581 | -0.51277 | -0.48915 | 0.33304 | 0.35666 | +85.866 | False | False |
| 303 | T2 | 1.03223 | 0.5 | -0.91006 | -1.19750 | -1.09807 | 0.28744 | 0.18801 | +98.763 | False | False |
| 303 | T3 | 11.09375 | 0.5 | -0.35798 | -0.67060 | -0.52518 | 0.31262 | 0.16720 | +87.763 | False | False |

| Seed | L4 raw 1024 | L4 G2 1024 | L4 raw OOD K12 | L4 G2 OOD K12 | Stress finite |
| --- | --- | --- | --- | --- | --- |
| 101 | 2.74957 | 5.53214 | 35.94% | 35.55% | True |
| 202 | 2.76518 | 2.76518 | 32.03% | 39.84% | True |
| 303 | 2.79031 | 4.19312 | 37.50% | 33.98% | True |

## G3 · Quantized inference

0 OOR / 3,002,294,009,100 audited values. 0 nonfinite observations.

Counts cover audited inference stores, excluding standalone tests and training. Weights count once per precision evaluation, including W8A8 group padding. Saturation counts use inputs before clipping. A zero count is empirical for the measured stores. L2 has no recurrent Ewald bank. L3 has no sphere, PCS or bank. Only L1 runs row-wise power-of-two storage.

| Store | Values | OOR | Nonfinite |
| --- | --- | --- | --- |
| ewald_pow2 | 171,530,256,384 | 0 | 0 |
| ewald_q411 | 1,079,915,839,488 | 0 | 0 |
| linear | 1,173,450,316,044 | 0 | 0 |
| pcs_initial | 196,608,000 | 0 | 0 |
| pcs_store | 63,921,192,960 | 0 | 0 |
| sphere | 301,505,347,584 | 0 | 0 |
| w8a8 | 211,774,448,640 | 0 | 0 |

The linear policy uses dyadic Q1.15 inputs, weights, biases and outputs, including the direct residual projection. Sphere sites use Q2.14. PCS initial and recurrent writes use radius 1 − 2⁻¹⁴, leaving 1/65536 of positive headroom even with a half-LSB feedback carry in exact arithmetic. Bank stores use Q4.11 except for row_pow2. W8A8 uses separate weight-group and activation scales.

Deltas subtract raw FP32 scores. Positive recall and negative bpb deltas are favorable. Each row below averages seeds, including the per-seed worst losses. G3 requires every L1 mode and seed to lose at most 0.01 bpb and 0.5 pp at the tested conditions, with zero audited saturation on all arms. Scored accuracy losses include T3 ID and OOD at K4/8/12 and T2 queries. A dash means unmeasured.

| Arm / mode | δ256 bpb | δ1024 bpb | δdrift | δR1 pp | δR4 pp | δR8 pp | δOOD pp | Worst δbpb | Worst loss pp |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 / q115_nearest | +0.00043 | -0.00020 | -0.00062 | +0.651 | -0.521 | +0.521 | +0.000 | +0.00054 | +0.781 |
| L1 / q115_truncate | +0.00109 | +0.00046 | -0.00063 | +0.651 | -0.521 | +0.651 | -0.260 | +0.00124 | +0.781 |
| L1 / w8a8 | +0.00017 | +0.00031 | +0.00014 | +0.651 | -0.130 | +0.651 | -0.391 | +0.00031 | +1.172 |
| L1 / feedback | +0.00048 | -0.00019 | -0.00066 | +0.651 | -0.521 | +0.651 | +0.000 | +0.00054 | +0.781 |
| L1 / row_pow2 | +0.00035 | +0.00036 | +0.00001 | +0.130 | +0.000 | +0.000 | +0.000 | +0.00039 | +0.391 |
| L2 / q115_nearest | +0.00070 | +0.00073 | +0.00003 | +0.000 | — | — | -0.651 | +0.00080 | +0.651 |
| L2 / q115_truncate | +0.00204 | +0.00209 | +0.00005 | +0.000 | — | — | -0.651 | +0.00217 | +0.781 |
| L2 / w8a8 | +0.00023 | +0.00013 | -0.00011 | +0.130 | — | — | -0.130 | +0.00023 | +0.781 |
| L2 / feedback | +0.00075 | +0.00078 | +0.00003 | +0.000 | — | — | -0.391 | +0.00085 | +0.521 |
| L3 / q115_nearest | +0.00000 | +0.00001 | +0.00001 | +0.000 | — | — | +0.000 | +0.00001 | +0.000 |
| L3 / w8a8 | +0.00447 | +0.00742 | +0.00294 | -0.130 | — | — | -0.781 | +0.00977 | +1.823 |
| L4 / q115_nearest | +0.01344 | +0.01355 | +0.00011 | +4.557 | — | — | -0.651 | +0.01396 | +0.651 |
| L4 / q115_truncate | +0.03637 | +0.03640 | +0.00003 | +4.427 | — | — | -0.521 | +0.03730 | +0.521 |
| L4 / w8a8 | +0.00016 | +0.00034 | +0.00018 | -0.130 | — | — | -0.781 | +0.00034 | +1.302 |
| L4 / feedback | +0.01518 | +0.01483 | -0.00035 | +4.427 | — | — | -0.130 | +0.01551 | +0.260 |
| L5 / q115_nearest | +0.00096 | -0.00063 | -0.00159 | +0.911 | — | — | -0.260 | +0.00096 | +0.911 |
| L5 / q115_truncate | +0.00203 | +0.00044 | -0.00160 | +0.911 | — | — | -0.781 | +0.00210 | +1.302 |
| L5 / w8a8 | +0.00023 | +0.00030 | +0.00008 | +0.130 | — | — | -0.781 | +0.00030 | +1.432 |
| L5 / feedback | +0.00089 | -0.00054 | -0.00142 | +0.911 | — | — | -0.391 | +0.00095 | +0.781 |

### L1 by seed

| Arm / mode | δ256 bpb | δ1024 bpb | δdrift | δR1 pp | δR4 pp | δR8 pp | δOOD pp | Worst δbpb | Worst loss pp |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 / q115_nearest | +0.00067 | +0.00085 | +0.00018 | +1.172 | +0.781 | +0.391 | +0.000 | +0.00085 | +0.000 |
| 101 / q115_truncate | +0.00183 | +0.00220 | +0.00037 | +1.172 | +0.781 | +0.391 | +0.000 | +0.00220 | +0.000 |
| 101 / w8a8 | +0.00025 | +0.00030 | +0.00005 | +0.781 | +0.000 | +0.781 | -0.391 | +0.00030 | +1.172 |
| 101 / feedback | +0.00086 | +0.00083 | -0.00002 | +1.172 | +0.781 | +0.391 | +0.000 | +0.00086 | +0.000 |
| 101 / row_pow2 | +0.00070 | +0.00082 | +0.00011 | +0.391 | +0.000 | -0.391 | +0.000 | +0.00082 | +0.391 |
| 202 / q115_nearest | +0.00002 | +0.00017 | +0.00015 | +0.781 | -1.172 | +0.781 | +0.000 | +0.00017 | +1.172 |
| 202 / q115_truncate | +0.00012 | +0.00018 | +0.00007 | +1.172 | -1.172 | +0.781 | +0.000 | +0.00018 | +1.172 |
| 202 / w8a8 | +0.00013 | +0.00027 | +0.00014 | +0.000 | -1.172 | +0.000 | +0.391 | +0.00027 | +1.172 |
| 202 / feedback | +0.00001 | +0.00021 | +0.00020 | +0.781 | -1.172 | +0.781 | +0.000 | +0.00021 | +1.172 |
| 202 / row_pow2 | +0.00001 | +0.00003 | +0.00001 | +0.000 | +0.000 | +0.000 | +0.000 | +0.00003 | +0.391 |
| 303 / q115_nearest | +0.00058 | -0.00161 | -0.00220 | +0.000 | -1.172 | +0.391 | +0.000 | +0.00058 | +1.172 |
| 303 / q115_truncate | +0.00133 | -0.00100 | -0.00233 | -0.391 | -1.172 | +0.781 | -0.781 | +0.00133 | +1.172 |
| 303 / w8a8 | +0.00012 | +0.00035 | +0.00023 | +1.172 | +0.781 | +1.172 | -1.172 | +0.00035 | +1.172 |
| 303 / feedback | +0.00056 | -0.00161 | -0.00216 | +0.000 | -1.172 | +0.781 | +0.000 | +0.00056 | +1.172 |
| 303 / row_pow2 | +0.00034 | +0.00023 | -0.00011 | +0.000 | +0.000 | +0.391 | +0.000 | +0.00034 | +0.391 |

### Live R_stick

Live stuck rates were 0.32% nearest, 0.25% truncate and 0.30% feedback. Feedback minus nearest at 1024 was +0.00036 bpb and -0.033 pp recall across 12 PCS runs.

An eligible channel previously held a nonzero code and the unrounded candidate changed. A stuck write returned the previous code. Rates pool counts, while paired deltas average the same 12 runs. δdrift measures the change in 1024 minus 256, distinct from the change at 1024 alone.

| Mode | Stuck | Eligible | Stuck % | vs nearest 256 | vs nearest 1024 | vs nearest drift | vs nearest R1 pp |
| --- | --- | --- | --- | --- | --- | --- | --- |
| q115_nearest | 60,891,098 | 18,887,552,776 | 0.322387 | +0.00000 | +0.00000 | +0.00000 | +0.000 |
| q115_truncate | 47,661,233 | 18,865,183,139 | 0.252641 | +0.00650 | +0.00648 | -0.00002 | -0.033 |
| feedback | 55,815,370 | 18,888,164,554 | 0.295504 | +0.00044 | +0.00036 | -0.00008 | -0.033 |

## G4 · Prefix recall and arithmetic

T2 uses 256 records per condition at T=1024. Permutation replaces the first 44 tokens with another row’s prefix under a seeded random permutation. Decoy redraws values while preserving original labels. Permutations left 1, 3 and 1 prefixes unchanged across seeds 101, 202 and 303. Independent redraws retained the true value on 17, 19 and 9 rows. The paired gap measures sensitivity to the real prefix. Chance is 6.25%. G4 requires L1 R1 ≥95%, R4 ≥80%, L2 R1 ≤15% and both L1 controls ≤10%. T3 OOD mixes equal counts of parity and mod-5 expressions at depths 5–8, giving 35% chance.

| Seed | Arm | R1 | Perm | Decoy | Gap pp | R4 | R8 | T3 ID K4 | OOD K4 | vs chance pp | OOD K8 | OOD K12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Mean | L1 | 5.99% | 6.77% | 6.25% | -0.781 | 6.38% | 6.90% | 55.60% | 39.71% | +4.714 | 40.36% | 39.71% |
| Mean | L2 | 6.77% | 6.77% | 6.77% | +0.000 | 6.90% | 6.77% | 91.41% | 72.79% | +37.786 | 74.22% | 73.83% |
| Mean | L3 | 12.89% | 7.94% | 5.99% | +4.948 | 19.14% | 17.19% | 58.33% | 35.29% | +0.286 | 34.24% | 34.51% |
| Mean | L4 | 22.40% | 7.42% | 6.25% | +14.974 | 22.14% | 15.23% | 43.62% | 36.46% | +1.458 | 35.03% | 35.16% |
| Mean | L5 | 6.25% | 6.51% | 6.51% | -0.260 | 7.42% | 8.07% | 75.65% | 64.45% | +29.453 | 65.49% | 65.76% |
| 101 | L1 | 5.47% | 6.25% | 5.47% | -0.781 | 7.42% | 6.25% | 49.22% | 37.89% | +2.891 | 38.28% | 38.28% |
| 101 | L2 | 5.08% | 5.08% | 5.08% | +0.000 | 7.81% | 5.47% | 93.36% | 74.22% | +39.219 | 74.22% | 73.44% |
| 101 | L3 | 14.84% | 10.55% | 7.42% | +4.297 | 21.48% | 21.48% | 58.59% | 32.03% | -2.969 | 31.64% | 32.03% |
| 101 | L4 | 28.52% | 7.03% | 5.86% | +21.484 | 24.61% | 16.80% | 44.53% | 36.33% | +1.328 | 35.94% | 35.94% |
| 101 | L5 | 4.69% | 4.69% | 5.08% | +0.000 | 8.59% | 8.98% | 77.73% | 67.19% | +32.188 | 71.48% | 71.09% |
| 202 | L1 | 5.08% | 6.64% | 5.47% | -1.562 | 6.64% | 8.20% | 46.48% | 34.77% | -0.234 | 35.55% | 34.77% |
| 202 | L2 | 5.08% | 5.08% | 5.08% | +0.000 | 7.03% | 6.64% | 98.44% | 89.84% | +54.844 | 89.45% | 89.45% |
| 202 | L3 | 10.16% | 8.20% | 6.25% | +1.953 | 12.50% | 12.89% | 48.05% | 34.77% | -0.234 | 32.42% | 32.81% |
| 202 | L4 | 24.61% | 7.81% | 5.86% | +16.797 | 20.31% | 13.28% | 42.97% | 35.94% | +0.938 | 32.03% | 32.03% |
| 202 | L5 | 6.25% | 7.03% | 6.64% | -0.781 | 8.59% | 8.98% | 86.72% | 73.05% | +38.047 | 73.44% | 73.83% |
| 303 | L1 | 7.42% | 7.42% | 7.81% | +0.000 | 5.08% | 6.25% | 71.09% | 46.48% | +11.484 | 47.27% | 46.09% |
| 303 | L2 | 10.16% | 10.16% | 10.16% | +0.000 | 5.86% | 8.20% | 82.42% | 54.30% | +19.297 | 58.98% | 58.59% |
| 303 | L3 | 13.67% | 5.08% | 4.30% | +8.594 | 23.44% | 17.19% | 68.36% | 39.06% | +4.063 | 38.67% | 38.67% |
| 303 | L4 | 14.06% | 7.42% | 7.03% | +6.641 | 21.48% | 15.62% | 43.36% | 37.11% | +2.109 | 37.11% | 37.50% |
| 303 | L5 | 7.81% | 7.81% | 7.81% | +0.000 | 5.08% | 6.25% | 62.50% | 53.12% | +18.125 | 51.56% | 52.34% |

## G5 · Throughput, power and cleanup

Wall 1210.97 s against <1,000 s. NVML peak 1639 MiB, mean 77.75 W, 26.071 Wh, 0.6365 mJ/train token, 1571.1 train tok/J including evaluation.

Strict campaign teardown FAILED • PyTorch 512 B allocated, 2,097,152 B reserved before exit • NVML 2 → 2 MiB, 0 compute PIDs.

The campaign retained 512 B in a 2 MiB reservation before the worker exited. The driver returned to its initial usage with no compute PIDs. The guard returned a failure and the saved measurements were reduced offline on CPU. A shorter diagnostic could not reproduce the retained allocation. Its cause remains unresolved.

The delivered runner adds bounded cache cleanup retries, records per-attempt counters, and preserves a partial reduction on cleanup failure. The updated runner passed a separate guarded 20-step check with 0 B allocated and reserved and identical T2 losses. This recheck does not verify cleanup at campaign scale. The JSON contains the original measurement source hashes, the cleanup patch and the updated runner hash. The embedded phase_a is the original preflight. STAGE2B_PHASE_A.json holds the separate recheck.

The GPU sampler integrated 12,046 NVML samples over 1207.10 s at nominal 100 ms spacing. Peak board power reached 80.18 W. Campaign energy is gross board energy over that span. The denominator is training tokens. The training-only windows below sum to 15.802 Wh. The wall clock runs from script startup through the post-worker GPU check. It excludes Phase A and report generation.

G5 also requires all updates in ≤75 training seconds per arm, at least 60k tok/s on every arm and 150k on L1, ≤2.5 GiB peak memory, finite training and evaluation, and verified teardown.

| Seed | Arm | Train s | tok/s | MiB | W | mJ/tok | tok/J | Wh | Max ‖g‖ | OOR | NaN/Inf |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | L1 | 52.75 | 186,363 | 1593 | 79.13 | 0.42461 | 2355.1 | 1.1595 | 7.5892 | 0 | 0 |
| 101 | L2 | 47.24 | 208,106 | 1495 | 79.42 | 0.38164 | 2620.2 | 1.0421 | 15.53 | 0 | 0 |
| 101 | L3 | 32.71 | 300,540 | 947 | 79.40 | 0.26420 | 3785.0 | 0.7214 | 9.6679 | 0 | 0 |
| 101 | L4 | 53.48 | 183,823 | 1609 | 78.96 | 0.42956 | 2328.0 | 1.1730 | 6.4716 | 0 | 0 |
| 101 | L5 | 52.82 | 186,115 | 1639 | 79.42 | 0.42671 | 2343.5 | 1.1652 | 9.9059 | 0 | 0 |
| 202 | L1 | 52.67 | 186,642 | 1597 | 79.22 | 0.42443 | 2356.1 | 1.1590 | 5.855 | 0 | 0 |
| 202 | L2 | 47.15 | 208,503 | 1497 | 79.42 | 0.38090 | 2625.3 | 1.0401 | 22.675 | 0 | 0 |
| 202 | L3 | 32.71 | 300,534 | 947 | 79.48 | 0.26445 | 3781.5 | 0.7221 | 11.166 | 0 | 0 |
| 202 | L4 | 53.56 | 183,544 | 1607 | 79.53 | 0.43331 | 2307.8 | 1.1832 | 5.4687 | 0 | 0 |
| 202 | L5 | 52.85 | 186,020 | 1639 | 79.49 | 0.42730 | 2340.3 | 1.1668 | 13.588 | 0 | 0 |
| 303 | L1 | 52.66 | 186,662 | 1597 | 79.24 | 0.42449 | 2355.8 | 1.1591 | 17.446 | 0 | 0 |
| 303 | L2 | 47.06 | 208,896 | 1497 | 79.46 | 0.38040 | 2628.8 | 1.0388 | 12.455 | 0 | 0 |
| 303 | L3 | 32.74 | 300,247 | 947 | 79.49 | 0.26474 | 3777.3 | 0.7229 | 10.396 | 0 | 0 |
| 303 | L4 | 53.53 | 183,635 | 1607 | 79.52 | 0.43305 | 2309.2 | 1.1825 | 8.9755 | 0 | 0 |
| 303 | L5 | 52.80 | 186,189 | 1639 | 79.53 | 0.42716 | 2341.0 | 1.1664 | 11.645 | 0 | 0 |

### Training trajectories

The entries show the first and final 40 task updates in nats. Each task has 400 updates per run.

| Seed | Arm | T1 first → last | T2 first → last | T3 first → last | Clipped % |
| --- | --- | --- | --- | --- | --- |
| 101 | L1 | 3.0638 → 1.9565 | 2.8296 → 2.7751 | 1.2003 → 0.6574 | 12.08% |
| 101 | L2 | 2.9949 → 1.9943 | 2.8270 → 2.7772 | 1.2045 → 0.3646 | 17.33% |
| 101 | L3 | 3.0107 → 2.0399 | 2.8437 → 2.2235 | 1.2218 → 0.5739 | 29.17% |
| 101 | L4 | 3.0546 → 1.8822 | 2.8267 → 2.5003 | 1.1978 → 1.1047 | 3.17% |
| 101 | L5 | 3.0435 → 1.9495 | 2.8300 → 2.7120 | 1.1973 → 0.5253 | 14.92% |
| 202 | L1 | 3.0390 → 1.9270 | 2.8474 → 2.7748 | 1.2059 → 0.5708 | 13.67% |
| 202 | L2 | 3.0319 → 2.0241 | 2.8441 → 2.7751 | 1.2031 → 0.1080 | 19.67% |
| 202 | L3 | 3.0259 → 2.0931 | 2.8772 → 2.1367 | 1.2355 → 0.6719 | 28.00% |
| 202 | L4 | 3.0774 → 1.8974 | 2.8323 → 2.5584 | 1.2008 → 1.1321 | 3.08% |
| 202 | L5 | 3.0511 → 1.9703 | 2.8449 → 2.6976 | 1.1880 → 0.4187 | 15.33% |
| 303 | L1 | 3.0554 → 2.0119 | 2.8361 → 2.7694 | 1.1982 → 0.4179 | 17.50% |
| 303 | L2 | 3.0059 → 1.9906 | 2.8325 → 2.7756 | 1.2032 → 0.1996 | 21.67% |
| 303 | L3 | 2.9500 → 1.8553 | 2.8584 → 2.3659 | 1.2824 → 0.5052 | 30.42% |
| 303 | L4 | 3.0789 → 1.9174 | 2.8329 → 2.4804 | 1.2013 → 0.7126 | 6.25% |
| 303 | L5 | 3.0762 → 2.0138 | 2.8345 → 2.7757 | 1.1965 → 0.4832 | 17.33% |

## Exit control and Track E

Exit condition numbers for seeds 101/202/303 were 1.0000 / 1.0000 / 1.0000 for L1 and 2.0445 / 2.0025 / 1.9781 for L5.

The structural control requires a non-isometric L5 with a pre-clip gradient norm below 50. The Stage-2 task comparison also requires L1 to win OOD K12 by 5 pp, improve over its own K4 by 3 pp, stay within 1 pp of L5 ID K4 or better and retain ID accuracy within 1 pp at K8 and K12.

| Seed | Arm | Condition | Determinant | Max ‖g‖ | OOD K12 − K4 pp |
| --- | --- | --- | --- | --- | --- |
| 101 | L1 | 1.0000001 | 1.0000001 | 7.5892 | +0.391 |
| 101 | L5 | 2.0444828 | 0.00020937942 | 9.9059 | +3.906 |
| 202 | L1 | 1.0000001 | 1.0000005 | 5.855 | +0.000 |
| 202 | L5 | 2.0025427 | 5.7835624e-05 | 13.588 | +0.781 |
| 303 | L1 | 1.0000001 | 0.99999994 | 17.446 | -0.391 |
| 303 | L5 | 1.9780829 | 7.83699e-05 | 11.645 | -0.781 |

| Test | Result | Probe | Max streaming logit error |
| --- | --- | --- | --- |
| E0 | PASS | Zero-bank replay | 8.941e-07 |
| E1 | PASS | Decayed-bank replay | 7.898e-07 |
| E2 | PASS | Read-after-write | — |
| E3 | PASS | Quantized replay | 0.0006737 |
| E4 | PASS | Scalar sticking | — |
| E5 | PASS | Moving field | — |

Track E runs on the initialized L1 model. E0, E1 and E3 require bit-exact serialization and rollback, with separate whole-sequence logit tolerances of 1e−5 for floating point and 0.01 for E3. Full precision-mode site peaks, all training losses and pre-clip norms, per-task kicks, calibration grids, source hashes and per-run sample counts are in [STAGE2B_VERDICT.json](STAGE2B_VERDICT.json).
