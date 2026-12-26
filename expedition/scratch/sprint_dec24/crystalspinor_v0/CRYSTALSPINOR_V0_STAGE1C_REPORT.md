# CrystalSpinor-0 Stage-1C · RTX 3080 Laptop

**FALSIFIED** · 15 runs · 6,750 updates · 749.74 s · $0 cloud

G1 FAIL · G2 FAIL · G3 FAIL · G4 FAIL · G5 PASS · exit_control FAIL

L1 averaged 208,526 tokens/s. Single-key recall was 9.38%, against 9.38% after prefix permutation. The 85% hard floor applies per seed.
At 256 bytes L1 averaged 3.52353 bpb versus 3.37352 for L3. At 1024 bytes those values were 3.52233 and 3.60304.
L4 matched 0/9 held-out contracting pairs at |Δλ| ≤ 0.05, 0/9 at ≤ 0.02. The phase comparison remains inconclusive without matched contraction.


The verdict applies to the tested 450-update schedule. Reaching the update budget alone does not establish statistical convergence.
All seeds use the same cached WikiText-2 split as Stage-1B. The JSON retains split hashes, every loss, every evaluation cell, the calibration grid and store counts.
Each update processes 32 × 256 tokens in one pass at K=4 with two shared blocks, BF16 training projections and FP32 geometry. AdamW follows a cosine schedule. T1, T2 and T3 rotate in order.

## G1 · Byte modeling

Mean ± sample standard deviation over 101, 202 and 303. The 256, 512 and 1024 contexts score the same 8,192 held-out positions at K=4. Drift is 1024 minus 256, paired by seed.

| Arm | 256 bpb | 1024 bpb | Drift |
| --- | --- | --- | --- |
| L1 | 3.523526 ± 0.042032 | 3.522330 ± 0.045896 | -0.001197 ± 0.004814 |
| L2 | 3.478204 ± 0.106675 | 3.475781 ± 0.106684 | -0.002423 ± 0.000500 |
| L3 | 3.373521 ± 0.050075 | 3.603042 ± 0.060522 | 0.229521 ± 0.095656 |
| L4 | 3.691215 ± 0.361608 | 3.685246 ± 0.350396 | -0.005969 ± 0.011320 |
| L5 | 3.474913 ± 0.063555 | 3.471050 ± 0.062975 | -0.003863 ± 0.000642 |

## G2 · Contraction and recovery

L4 matched 0/9 held-out contracting pairs at |Δλ| ≤ 0.05, 0/9 at ≤ 0.02.

λ is log(distance at K8 / initial distance) divided by four after a K4 kick. Recovery is 100 × (1 − distance ratio). The table first averages three tasks per seed. L3 uses an additive perturbation of norm 0.01 per triple. Spin arms use a 0.01 radian tangent kick.

| Arm | λ | Recovery % |
| --- | --- | --- |
| L1 | -0.37244 ± 0.15568 | 47.4406 ± 54.3831 |
| L2 | -0.18353 ± 0.32184 | 1.0296 ± 82.3143 |
| L3 | 0.00854 ± 0.00691 | -3.5746 ± 3.0005 |
| L4 | -1.70503 ± 0.00980 | 97.4648 ± 2.4717 |
| L5 | -0.56767 ± 0.27456 | 81.4492 ± 13.4312 |

One setting per L4 checkpoint minimizes the absolute pooled calibration gap after a 5 × 4 grid and bisection on sign-changing edges. Both state and Ewald fields scale together. The anchor remains fixed. Each task is then tested separately on held-out probes.

| Seed | Gain | dt | Fit λ1 | Fit λ4 | T1 Δ abs | T2 Δ abs | T3 Δ abs | 2.5× finite |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | 2.0 | 2.0 | -0.527039 | -0.523104 | 0.059963 | 1.573381 | 2.340204 | True |
| 202 | 1.0 | 1.0 | 0.037359 | -0.779101 | 1.242382 | 0.502545 | 2.756684 | True |
| 303 | 1.0 | 1.0 | -0.323463 | -0.815692 | 0.559496 | 0.687183 | 2.391397 | True |

## G3 · Quantized storage

Linear 0/300,959,249,112, Q4.11 0/258,201,354,240, per-row pow2 112/86,067,118,080 out of range. PCS writes 378,289/17,930,649,600, spheres 8,575,446/85,013,379,072.

Counts include every audited write across applicable evaluation modes. A saturation means the unrounded input lies outside the representable interval. Positive unity is outside strict Q1.15. The Q4.11 step is 2⁻¹¹ with range [−8, 8 − 2⁻¹¹]. The √32 bound assumes orthogonal keys. Learned keys require the empirical check below.

| Store | Values | OOR | NaN/Inf |
| --- | --- | --- | --- |
| ewald_pow2 | 86067118080 | 112 | 0 |
| ewald_store | 258201354240 | 0 | 0 |
| linear | 300959249112 | 0 | 0 |
| pcs_initial | 37601280 | 990624 | 0 |
| pcs_store | 17930649600 | 378289 | 0 |
| sphere | 85013379072 | 8575446 | 0 |
| w8a8 | 50375854080 | 239660 | 0 |

W8A8 uses symmetric 127-code magnitudes with groups of 128 weights and dynamic activation scales. Q1.15 uses covering dyadic linear scales and strict sphere stores. Only PCS rounding changes between nearest, truncate and residual feedback. The row comparison substitutes per-row dyadic Q1.15 Ewald writes for static Q4.11. All arithmetic between stores is widened.

Positive bpb deltas mean degradation. Positive recall deltas mean improvement. Each delta is paired against FP32. L3 has no PCS and L2 has no recurrent bank.

| Arm | Mode | Δ256 bpb | Δ1024 bpb | ΔT2 fraction |
| --- | --- | --- | --- | --- |
| L1 | q115_nearest | 0.0005000 ± 0.0004783 | 0.0005541 ± 0.0011541 | 0.0000000 ± 0.0000000 |
| L1 | q115_truncate | 0.0012759 ± 0.0009498 | 0.0019874 ± 0.0017338 | 0.0000000 ± 0.0000000 |
| L1 | feedback | 0.0007823 ± 0.0001368 | 0.0008710 ± 0.0011008 | 0.0000000 ± 0.0000000 |
| L1 | row_pow2 | 0.0001892 ± 0.0002067 | 0.0007823 ± 0.0010373 | 0.0000000 ± 0.0000000 |
| L1 | w8a8 | -0.0001743 ± 0.0001944 | 0.0000670 ± 0.0003137 | 0.0000000 ± 0.0312500 |
| L2 | q115_nearest | 0.0002067 ± 0.0001771 | 0.0005030 ± 0.0003885 | 0.0000000 ± 0.0000000 |
| L2 | q115_truncate | 0.0006229 ± 0.0005982 | 0.0008130 ± 0.0008326 | 0.0000000 ± 0.0000000 |
| L2 | feedback | 0.0006011 ± 0.0003831 | 0.0004194 ± 0.0002629 | 0.0000000 ± 0.0000000 |
| L2 | w8a8 | 0.0001984 ± 0.0002171 | 0.0002141 ± 0.0001738 | 0.0000000 ± 0.0000000 |
| L3 | q115_nearest | -0.0000009 ± 0.0000033 | 0.0000013 ± 0.0000052 | 0.0000000 ± 0.0000000 |
| L3 | w8a8 | 0.0006595 ± 0.0009115 | 0.0055397 ± 0.0043965 | -0.0104167 ± 0.0180422 |
| L4 | q115_nearest | 0.0100558 ± 0.0053721 | 0.0124612 ± 0.0042537 | 0.0000000 ± 0.0000000 |
| L4 | q115_truncate | 0.0230357 ± 0.0162049 | 0.0281725 ± 0.0141770 | 0.0000000 ± 0.0000000 |
| L4 | feedback | 0.0107029 ± 0.0047496 | 0.0122996 ± 0.0046025 | 0.0000000 ± 0.0000000 |
| L4 | row_pow2 | 0.0092077 ± 0.0048627 | 0.0124730 ± 0.0038054 | 0.0000000 ± 0.0000000 |
| L4 | w8a8 | 0.0003896 ± 0.0004372 | 0.0003080 ± 0.0004134 | 0.0000000 ± 0.0000000 |
| L5 | q115_nearest | 0.0005177 ± 0.0004912 | 0.0005185 ± 0.0003476 | 0.0000000 ± 0.0000000 |
| L5 | q115_truncate | 0.0010594 ± 0.0009640 | 0.0011347 ± 0.0009408 | 0.0000000 ± 0.0000000 |
| L5 | feedback | 0.0004736 ± 0.0004567 | 0.0002657 ± 0.0003123 | 0.0000000 ± 0.0000000 |
| L5 | row_pow2 | 0.0004462 ± 0.0004383 | 0.0004871 ± 0.0001621 | 0.0000000 ± 0.0000000 |
| L5 | w8a8 | -0.0001954 ± 0.0000713 | -0.0001542 ± 0.0000619 | 0.0000000 ± 0.0000000 |

### Live R_stick

On 1,195,376,640 contraction rates from the nearest-even trajectories, the scalar null retained code 1 on 289,720,063 and code 2 on 80,400,631 under half-even. Truncation retained them on 0 and 0 respectively.

The denominator counts nonzero previous PCS codes whose unrounded update differs from the previous stored value. The numerator counts identical codes after rounding. Residual feedback adds the previous rounding error to the new candidate. The JSON also records scalar code-1 and code-2 controls based on learned contraction rates. A fixed code alone does not establish learned digital memory.

Pooled counts over all 12 spin checkpoints and paired mean differences from nearest-even.

- q115_nearest 10233935/4776254119 (0.2142670%), Δ4× +0.00000000 bpb, Δrecall +0.0000 pp
- q115_truncate 8217951/4773865034 (0.1721446%), Δ4× +0.00451773 bpb, Δrecall +0.0000 pp
- feedback 9356738/4776334972 (0.1958979%), Δ4× -0.00004526 bpb, Δrecall +0.0000 pp

## G4 · Recall and hierarchical reasoning

T2 uses 32 examples per condition at length 1024. The permutation null shuffles prefixes across examples and preserves the query and target. Decoys redraw written values. Chance is 1/16. T3 uses balanced parity and mod-5 examples, training depths 1–4 and OOD depths 5–8. All accuracies are fractions.

| Arm | 1 key | 4 keys | 8 keys | Permutation | Decoy |
| --- | --- | --- | --- | --- | --- |
| L1 | 0.0938 ± 0.0312 | 0.0938 ± 0.0827 | 0.0417 ± 0.0180 | 0.0938 ± 0.0312 | 0.0938 ± 0.0312 |
| L2 | 0.0521 ± 0.0180 | 0.0521 ± 0.0180 | 0.0625 ± 0.0000 | 0.0521 ± 0.0180 | 0.0521 ± 0.0180 |
| L3 | 0.1875 ± 0.2724 | 0.1667 ± 0.1301 | 0.0833 ± 0.0361 | 0.0417 ± 0.0361 | 0.0417 ± 0.0361 |
| L4 | 0.0417 ± 0.0180 | 0.0208 ± 0.0180 | 0.0625 ± 0.0312 | 0.0417 ± 0.0180 | 0.0417 ± 0.0180 |
| L5 | 0.0625 ± 0.0312 | 0.0417 ± 0.0180 | 0.0417 ± 0.0477 | 0.0521 ± 0.0361 | 0.0625 ± 0.0312 |

| Arm | ID K4 | OOD K1 | OOD K4 | OOD K8 | OOD K12 |
| --- | --- | --- | --- | --- | --- |
| L1 | 0.3958 ± 0.0180 | 0.3438 ± 0.0625 | 0.3021 ± 0.1097 | 0.2812 ± 0.0827 | 0.3021 ± 0.1005 |
| L2 | 0.4792 ± 0.0180 | 0.3438 ± 0.1362 | 0.3021 ± 0.1005 | 0.3125 ± 0.1127 | 0.2917 ± 0.0902 |
| L3 | 0.4271 ± 0.1263 | 0.3125 ± 0.0625 | 0.3333 ± 0.0361 | 0.3125 ± 0.0541 | 0.3229 ± 0.0786 |
| L4 | 0.3229 ± 0.0361 | 0.3125 ± 0.0827 | 0.3854 ± 0.0477 | 0.3958 ± 0.0651 | 0.3958 ± 0.0651 |
| L5 | 0.4792 ± 0.1263 | 0.3854 ± 0.0477 | 0.3438 ± 0.0827 | 0.3854 ± 0.1301 | 0.3854 ± 0.1301 |

## G5 · Throughput and resource use

NVML 7,451 samples, 75.2279 W mean, 80.29 W peak, 15.607323 Wh, 1269 MiB peak. Teardown 0 B PyTorch, 2 MiB NVML, 0 compute PIDs.

Gross board power is sampled every 100 ms. Training rows use trapezoidal integration over each training window with nearest endpoint extension. Campaign energy includes warmup, evaluation and teardown. Peak board memory is sampled. PyTorch peaks are allocator counters.

| Arm | Steps/run | tok/s | Peak MiB | W | J/token | tokens/J | Wh/run |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 450 ± 0 | 208526.2 ± 2509.6 | 1249.0 ± 0.0 | 78.506 ± 0.866 | 0.00037654 ± 0.00000792 | 2656.57 ± 56.21 | 0.385574 ± 0.008107 |
| L2 | 450 ± 0 | 234401.3 ± 2443.8 | 1169.0 ± 0.0 | 78.972 ± 0.036 | 0.00033693 ± 0.00000349 | 2968.15 ± 30.59 | 0.345021 ± 0.003574 |
| L3 | 450 ± 0 | 174251.0 ± 698.2 | 1085.0 ± 0.0 | 79.268 ± 0.027 | 0.00045491 ± 0.00000197 | 2198.25 ± 9.51 | 0.465830 ± 0.002019 |
| L4 | 450 ± 0 | 203359.4 ± 2315.8 | 1259.0 ± 0.0 | 79.146 ± 0.047 | 0.00038922 ± 0.00000422 | 2569.43 ± 28.03 | 0.398564 ± 0.004324 |
| L5 | 450 ± 0 | 162882.6 ± 1023.6 | 1269.0 ± 0.0 | 79.110 ± 0.044 | 0.00048570 ± 0.00000277 | 2058.93 ± 11.79 | 0.497356 ± 0.002841 |

| Arm | Seed | T1/T2/T3 | s | Allocated MiB | Board MiB | W | J/token | tokens/J | Wh |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 150/150/150 | 17.499 | 982.61 | 1249.0 | 77.511259 | 0.00036793635 | 2717.8614 | 0.37676682 |
| L2 | 101 | 150/150/150 | 15.672 | 888.61 | 1169.0 | 78.937603 | 0.00033558599 | 2979.8622 | 0.34364005 |
| L3 | 101 | 150/150/150 | 21.250 | 841.80 | 1085.0 | 79.298828 | 0.00045711732 | 2187.6222 | 0.46808813 |
| L4 | 101 | 150/150/150 | 18.285 | 982.75 | 1259.0 | 79.09251 | 0.00039230773 | 2549.0193 | 0.40172312 |
| L5 | 101 | 150/150/150 | 22.474 | 1000.63 | 1269.0 | 79.158929 | 0.00048258765 | 2072.1625 | 0.49416975 |
| L1 | 202 | 150/150/150 | 17.626 | 982.61 | 1249.0 | 79.091246 | 0.0003781552 | 2644.4169 | 0.38723092 |
| L2 | 202 | 150/150/150 | 15.599 | 888.61 | 1169.0 | 79.009244 | 0.00033431986 | 2991.1474 | 0.34234354 |
| L3 | 202 | 150/150/150 | 21.086 | 841.80 | 1085.0 | 79.253727 | 0.00045331727 | 2205.9605 | 0.46419689 |
| L4 | 202 | 150/150/150 | 17.896 | 982.75 | 1259.0 | 79.182699 | 0.00038440961 | 2601.3918 | 0.39363544 |
| L5 | 202 | 150/150/150 | 22.747 | 1000.63 | 1269.0 | 79.073366 | 0.00048791502 | 2049.5373 | 0.49962498 |
| L1 | 303 | 150/150/150 | 17.916 | 982.61 | 1249.0 | 78.914556 | 0.00038352065 | 2607.4215 | 0.39272515 |
| L2 | 303 | 150/150/150 | 15.913 | 888.61 | 1169.0 | 78.969889 | 0.00034089801 | 2933.4287 | 0.34907956 |
| L3 | 303 | 150/150/150 | 21.132 | 841.80 | 1085.0 | 79.251414 | 0.00045430227 | 2201.1776 | 0.46520552 |
| L4 | 303 | 150/150/150 | 18.206 | 982.75 | 1259.0 | 79.161466 | 0.00039095043 | 2557.8691 | 0.40033324 |
| L5 | 303 | 150/150/150 | 22.678 | 1000.63 | 1269.0 | 79.097904 | 0.00048659546 | 2055.0952 | 0.49827375 |

Nonfinite checks cover training losses, gradient norms, final weights, evaluation workspaces, losses, margins and audited store candidates. This does not trace every temporary register.

## Per-run FP32 results

| Arm | Seed | Steps | tok/s | 256 bpb | Δ1024 | T2 | λ | OOR | NaN/Inf |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 450 | 210664.86 | 3.48079471 | -0.00338462 | 12.500% | -0.413431 | 285483 | 0 |
| L2 | 101 | 450 | 235223.18 | 3.48730047 | -0.00184744 | 6.250% | -0.056351 | 267164 | 0 |
| L3 | 101 | 450 | 173475.88 | 3.37245871 | +0.29206335 | 6.250% | 0.003923 | 207 | 0 |
| L4 | 101 | 450 | 201608.34 | 4.10620205 | -0.01903642 | 3.125% | -1.697971 | 895587 | 0 |
| L5 | 101 | 450 | 164030.16 | 3.40158466 | -0.00320472 | 6.250% | -0.285142 | 221523 | 0 |
| L1 | 202 | 450 | 209150.23 | 3.56482130 | +0.00432296 | 6.250% | -0.200365 | 299863 | 0 |
| L2 | 202 | 450 | 236328.30 | 3.36727240 | -0.00268224 | 3.125% | -0.549531 | 2097872 | 0 |
| L3 | 202 | 450 | 174830.59 | 3.32398609 | +0.27709363 | 0.000% | 0.005212 | 351 | 0 |
| L4 | 202 | 450 | 205985.22 | 3.44372144 | +0.00028343 | 3.125% | -1.700901 | 1189155 | 0 |
| L5 | 202 | 450 | 162063.81 | 3.51412770 | -0.00448737 | 9.375% | -0.833504 | 223661 | 0 |
| L1 | 303 | 450 | 205763.51 | 3.52496329 | -0.00452865 | 9.375% | -0.503525 | 267773 | 0 |
| L2 | 303 | 450 | 231652.54 | 3.58004005 | -0.00274072 | 6.250% | 0.055292 | 3065630 | 0 |
| L3 | 303 | 450 | 174446.44 | 3.42411954 | +0.11940549 | 50.000% | 0.016492 | 944 | 0 |
| L4 | 303 | 450 | 202484.67 | 3.52372226 | +0.00084478 | 6.250% | -1.716217 | 919787 | 0 |
| L5 | 303 | 450 | 162553.72 | 3.50902669 | -0.00389644 | 3.125% | -0.584361 | 449131 | 0 |

## Track E and numerical verification

CPU 3/3 isolated modes, 86 parity checks each. GPU 86/86 below 1e-4, max 1.8328428e-06. L1 microbenchmark 211,248.88 tok/s (79.69× Stage-1B).

The CUDA profiler observed _pcs_fwd, _ewald, _ewald, _pcs_bwd. No bmm or cuBLAS appeared in the isolated scan trace. Training used torch.compile only for bank_inputs, mix and factors.
PCS scans 16-event matrix products in a bounded projective gauge. For unit u, det(I − βuuᴴ) = 1 − β. The nonsingular SL representative divides by the complex square root of that determinant. The kernel keeps the Stage-1B final phase. Determinant checks cover both identities. The reverse kernel propagates the normalization and Hopf adjoints.
Ewald uses direct rank-one updates on a resident 48 × 32 FP32 bank per head. Saved innovations and chunk endpoints permit reverse reconstruction. The same kernel supports 32 × 32 banks. Finite differences use the independent FP64 recurrence.

| Probe | Test | Result | Evidence |
| --- | --- | --- | --- |
| E0 | Zero bank rollback | PASS | Exact replay, max logit gap 1.0281801e-06 |
| E1 | Decaying bank rollback | PASS | Exact replay, max logit gap 1.0728836e-06 |
| E2 | Static-key overwrite and read-order control | PASS | Exact overwrite, negative control detected |
| E3 | Quantized rollback | PASS | Exact replay, max logit gap 0.00079838932 |
| E4 | q=4/5 nearest vs truncate | PASS | −2…2 vs all zero |
| E5 | Moving-field refinement | PASS | 0.00252552, 0.0001615, 1.01527e-05 |

## Screening rules

Stage-1C uses the requested G1–G5 order. Stage-1B promotion cutoffs apply to the new context lengths and precision modes. G1 requires ≤0.08 bpb tax and ≥0.15 bpb long-context advantage. G2 requires contracting matches on all tasks, finite stress and ≥5 pp OOD K12 or ≥0.03 bpb advantage. Unmatched comparisons give no phase evidence.
G3 requires zero out-of-range writes and ≤0.01 bpb or ≤0.5 pp loss on every scored condition. G4 requires ≥95% single, ≥80% four-key, ≤15% local single and ≤10% nulls. G5 requires 450 updates within 60 s, ≥60K tokens/s, ≤2.5 GiB, ≤900 s overall, finite checks and verified cleanup.
The separate exit control retains the Stage-1B K12 and ID comparisons. A hard failure under the benchmark protocol on a complete schedule yields FALSIFIED. A failed promotion cutoff alone yields PARTIAL. Unmatched phase results are excluded from hard failures.

| Seed | Promotion tests failed | Hard failures |
| --- | --- | --- |
| 101 | G1, G2, G3, G4, exit_control | recall, precision, stability |
| 202 | G1, G2, G3, G4, exit_control | bytes, recall, precision, stability |
| 303 | G1, G2, G3, G4, exit_control | recall, precision |

## Calibration coverage

- Seed 101 had 3 bracket edges in 47 evaluations. L1 target -0.527039, L4 range -2.082677 to -0.311288.
- Seed 202 had 0 bracket edges in 20 evaluations. L1 target 0.037359, L4 range -2.696702 to -0.779101.
- Seed 303 had 0 bracket edges in 20 evaluations. L1 target -0.323463, L4 range -2.866474 to -0.815692.

## Reproduction

Use the aletheia-gpu virtual environment with isolated Python. Run test_stage1c_kernels.py with CUDA hidden under each of the three flags recorded in STAGE1C_CPU.json. Use the specified host resource guard for test_stage1c_kernels.py --gpu and run_stage1c_rtx3080.py. The latter keeps weights only in process memory. stage1c_report.py recomputes the tables from the JSON on CPU.
The reduction verified 78 arm/seed/precision combinations including score denominators, recurrent entry counts and energy arithmetic.

## Post-campaign per-row scale correction

All 24 additional PCS and 32 × 32 Ewald forward and backward comparisons at 256 and 1024 ticks passed. Maximum absolute error was 2.8044056e-06 against FP64.

The measured dynamic comparison used a rounded FP32 reciprocal. The first representable value above +32767/32768 multiplied by that reciprocal rounds to 1, so the scale can be one bit too small. The updated implementation directly compares the candidate extrema with the representable endpoints. Static Q4.11 and training are unchanged.
The separate GPU test covered 444 endpoint cases, maximum error 0.0, and 50,331,648 random writes per scheme at T=1024. Dynamic OOR 0, static OOR 0. Teardown 0 B and 2 MiB.
The campaign table retains every original out-of-range count. The corrected dynamic policy was tested on constructed inputs only. STAGE1C_ROW_POW2.patch records the change from the measured model to the current source. Reverse it on a copy to reproduce the original source hash.
