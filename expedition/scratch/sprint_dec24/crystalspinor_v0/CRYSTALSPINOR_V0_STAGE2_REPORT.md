# CrystalSpinor-0 Stage 2 · RTX 3080 Laptop

**FALSIFIED** · 18,000 updates across 15 runs · 1215.54 s

L1 beat RoPE at both lengths on 0/3 seeds. Mean L1 − RoPE was +3.34737 bpb at 256 and +2.69156 bpb at 1024. L1 recall minus permutation was -0.260 pp vs +23.438 pp for RoPE.

G1 **FAIL** · G2 **FAIL** · G3 **FAIL** · G4 **FAIL** · G5 **FAIL** · exit_control **FAIL**

E0 **PASS** · E1 **PASS** · E2 **PASS** · E3 **PASS** · E4 **PASS** · E5 **PASS**

L1 scored 46/768 with the original prefix and 48/768 after permutation. L3 scored 234/768 with the original prefix and 54/768 after permutation. L1 missed the recall gate.

0 OOR across 2,000,299,267,800 audited values. 0 nonfinite observations.

L1 throughput relative to RoPE was +8.86%. Board energy per token changed by -8.71%. The longest training window was 72.78 s. The end-to-end run exceeded 1,100 s by 115.54 s.

### What limited L1

The T1 result varied sharply across seeds. Seed 101 had a maximum pre-clipping gradient norm of 1,010,162.88 and scored 4.04743 bpb at 256. Seed 202 had a maximum pre-clipping gradient norm of 16.66 and scored 2.91890 bpb at 256. Seed 303 had a maximum pre-clipping gradient norm of 7,660,412.50 and scored 12.00622 bpb at 256. This association does not identify which change caused the instability.

L4 held-out contracting matches at 0.05 and 0.02 were 0/9 and 0/9. Both rates were negative in 2/9 pairs. The design cannot isolate a causal precession advantage on unmatched pairs. The largest L1 precision losses were 0.163184 bpb and 7.4219 pp. The endpoint fixes address range errors. Rounding still changes task performance.

## Three-seed results

FP32 at K4. Δ1024 is bpb at 1024 minus bpb at 256. Gap is recall minus permutation. λ averages all three tasks. OOR and nonfinite counts sum over seeds.

| Arm | Steps | tok/s | 256 | 1024 | Δ1024 | Recall | Perm | Decoy | Gap pp | T3 OOD | λ | OOR | NaN/Inf |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 1200 | 197,514 | 6.32418 | 6.31222 | -0.01197 | 5.990% | 6.250% | 5.859% | -0.260 | 35.156% | 0.3990 | 0 | 0 |
| L2 | 1200 | 222,461 | 7.88982 | 7.89138 | +0.00157 | 6.771% | 6.641% | 6.510% | +0.130 | 35.026% | 0.6781 | 0 | 0 |
| L3 | 1200 | 181,437 | 2.97682 | 3.62066 | +0.64384 | 30.469% | 7.031% | 6.250% | +23.438 | 34.635% | 0.0316 | 0 | 0 |
| L4 | 1200 | 194,035 | 3.53164 | 3.54156 | +0.00993 | 7.161% | 7.031% | 6.120% | +0.130 | 33.594% | -0.4911 | 0 | 0 |
| L5 | 1200 | 135,184 | 7.79779 | 9.32674 | +1.52896 | 6.510% | 7.031% | 7.161% | -0.521 | 39.193% | 0.5807 | 0 | 0 |

Each seed shared one list of 1,200 batches across the five models. The JSON records a SHA-256 digest over inputs, targets and positions per run. Updates cycled T1, T2 and T3 with batch and microbatch 32, sequence length 256 and four refinements. The optimizer was AdamW with cosine decay from 0.003, weight decay 0.01 and norm clipping at 1. CUDA graphs replayed the BF16 projection and FP32 geometry forward/backward passes. AdamW ran outside capture.

T1 used the Stage-1C cached WikiText-2 split with 16,384 bytes reserved for calibration. The full horizon gives 3,276,800 T1 byte labels, 102,400 T2 labels and 102,400 T3 labels per model. Eight distinct random keys have independent values, with all eight queried in random order at positions 136 to 248 every 16 tokens. T3 packs eight independent 32-token expressions per sequence. Earlier slots are visible causally. The training budget alone cannot establish convergence.

### Training loss in nats per target

Means of the first and last 40 updates per task. Uniform T2 loss is ln(16) = 2.77259.

| Arm | Seed | T1 first | T1 last | T2 first | T2 last | T3 first | T3 last |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 3.135731 | 2.711337 | 2.835256 | 2.777136 | 1.211420 | 1.151384 |
| L2 | 101 | 3.101067 | 5.364791 | 2.823084 | 2.957211 | 1.189835 | 1.218974 |
| L3 | 101 | 3.045286 | 2.142741 | 2.828562 | 2.163517 | 1.222615 | 0.781590 |
| L4 | 101 | 3.073300 | 1.887905 | 2.824704 | 2.774659 | 1.212630 | 0.376622 |
| L5 | 101 | 3.133309 | 4.618480 | 2.832404 | 2.942274 | 1.198057 | 1.151996 |
| L1 | 202 | 3.165895 | 2.064307 | 2.846766 | 2.775744 | 1.205077 | 0.760083 |
| L2 | 202 | 3.110492 | 8.589285 | 2.842010 | 2.913831 | 1.211531 | 1.297458 |
| L3 | 202 | 3.038428 | 2.050212 | 2.861151 | 2.289826 | 1.236080 | 0.756406 |
| L4 | 202 | 3.081801 | 1.859505 | 2.834734 | 2.774377 | 1.192049 | 1.013698 |
| L5 | 202 | 3.143994 | 9.521545 | 2.836503 | 2.995418 | 1.201288 | 1.157776 |
| L1 | 303 | 3.132921 | 8.349135 | 2.840257 | 2.864874 | 1.200838 | 1.153436 |
| L2 | 303 | 3.078868 | 2.334101 | 2.833273 | 2.774647 | 1.208759 | 1.122476 |
| L3 | 303 | 2.961030 | 1.976287 | 2.859102 | 2.413324 | 1.267660 | 0.435519 |
| L4 | 303 | 3.104289 | 1.851987 | 2.829837 | 2.530337 | 1.203348 | 0.727777 |
| L5 | 303 | 3.101365 | 2.130800 | 2.834004 | 2.775023 | 1.202930 | 0.805746 |

The raw gradient norms below are measured before clipping. Large finite spikes can dominate the optimizer even when no NaN or Inf appears.

| Arm | Seed | Median norm | Maximum norm | Updates above 1 | Share |
| --- | --- | --- | --- | --- | --- |
| L1 | 101 | 15.1249 | 1.01016e+06 | 1044 | 87.00% |
| L2 | 101 | 22046.4 | 7.28956e+06 | 961 | 80.08% |
| L3 | 101 | 0.727718 | 18.9334 | 352 | 29.33% |
| L4 | 101 | 0.439244 | 9.23942 | 110 | 9.17% |
| L5 | 101 | 149.985 | 4.71772e+06 | 1112 | 92.67% |
| L1 | 202 | 0.501917 | 16.6638 | 211 | 17.58% |
| L2 | 202 | 14038.1 | 5.1842e+06 | 1007 | 83.92% |
| L3 | 202 | 0.812043 | 11.1649 | 380 | 31.67% |
| L4 | 202 | 0.416028 | 8.48077 | 44 | 3.67% |
| L5 | 202 | 17695.5 | 1.66758e+07 | 1072 | 89.33% |
| L1 | 303 | 480.273 | 7.66041e+06 | 1084 | 90.33% |
| L2 | 303 | 1.05325 | 1521.2 | 619 | 51.58% |
| L3 | 303 | 0.805277 | 8.73126 | 359 | 29.92% |
| L4 | 303 | 0.453722 | 10.3448 | 68 | 5.67% |
| L5 | 303 | 0.540541 | 39.5559 | 200 | 16.67% |

## G1 · Byte modeling

The spin models apply a width-four depthwise convolution with three left pads before each block. Its initial taps are (0, 0, 0.5, 1). Each physical block adds 960 parameters. The mixer sigmoid starts at 0.5. L3 retains the original causal RoPE architecture. Trainable counts are L1 817,224, L2 817,224, L3 815,808, L4 817,532, L5 817,224. The spread relative to the smallest model is 0.211%.

Each seed scores the same 8,192 held-out byte positions at each length. The first table shows mean ± sample standard deviation.

| Arm | 256 bpb | 1024 bpb | Δ1024 |
| --- | --- | --- | --- |
| L1 | 6.32418 ± 4.95304 | 6.31222 ± 4.94687 | -0.01197 ± 0.00847 |
| L2 | 7.88982 ± 4.53837 | 7.89138 ± 4.54507 | 0.00157 ± 0.00774 |
| L3 | 2.97682 ± 0.10573 | 3.62066 ± 0.11663 | 0.64384 ± 0.09739 |
| L4 | 3.53164 ± 0.42260 | 3.54156 ± 0.41423 | 0.00993 ± 0.01999 |
| L5 | 7.79779 ± 5.38094 | 9.32674 ± 5.49056 | 1.52896 ± 2.65826 |

| Arm | Seed | 256 bpb | 1024 bpb | Δ1024 |
| --- | --- | --- | --- | --- |
| L1 | 101 | 4.0474266 | 4.0321504 | -0.0152762 |
| L2 | 101 | 7.7144620 | 7.7112797 | -0.0031824 |
| L3 | 101 | 3.0976875 | 3.7181992 | 0.6205117 |
| L4 | 101 | 3.8622811 | 3.8500986 | -0.0121826 |
| L5 | 101 | 6.5430442 | 11.1414736 | 4.5984295 |
| L1 | 202 | 2.9188971 | 2.9165612 | -0.0023359 |
| L2 | 202 | 12.5133242 | 12.5238234 | 0.0104992 |
| L3 | 202 | 2.9015224 | 3.6523051 | 0.7507827 |
| L4 | 202 | 3.6771095 | 3.7038191 | 0.0267096 |
| L5 | 202 | 13.6952399 | 13.6802072 | -0.0150327 |
| L1 | 303 | 12.0062203 | 11.9879365 | -0.0182838 |
| L2 | 303 | 3.4416618 | 3.4390411 | -0.0026207 |
| L3 | 303 | 2.9312372 | 3.4914704 | 0.5602331 |
| L4 | 303 | 3.0555198 | 3.0707716 | 0.0152518 |
| L5 | 303 | 3.1550768 | 3.1585460 | 0.0034692 |

| Seed | L1 − RoPE 256 | L1 − RoPE 1024 | L1 − RoPE recall pp | L1 − RoPE prefix gap pp | Both bpb wins |
| --- | --- | --- | --- | --- | --- |
| 101 | +0.949739 | +0.313951 | -30.469 | -27.734 | False |
| 202 | +0.017375 | -0.735744 | -23.438 | -23.047 | False |
| 303 | +9.074983 | +8.496466 | -19.531 | -20.312 | False |

## G2 · Contraction and kick recovery

L4 held-out contracting matches at 0.05 and 0.02 were 0/9 and 0/9. Both rates were negative in 2/9 pairs.

A 0.01 radian tangent kick follows K4. RoPE uses an additive perturbation of norm 0.01 per triple. The held-out probe uses 256 sequences per task, length 256 for T1/T2 and 32 for T3. The distance ratio is the root mean square of equal-sized batch ratios after four further loops. λ = ln(ratio)/4 and recovery = 100 × (1 − ratio). Negative recovery means expansion.

| Arm | Seed | λ T1 | λ T2 | λ T3 | Recovery T1 % | T2 % | T3 % |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 0.41410 | 0.21869 | 0.56429 | -424.036 | -139.830 | -855.578 |
| L2 | 101 | 1.03821 | 1.02972 | 0.89590 | -6261.364 | -6048.942 | -3500.290 |
| L3 | 101 | 0.03494 | 0.03052 | 0.06302 | -15.001 | -12.982 | -28.668 |
| L4 | 101 | -0.30791 | -0.27739 | -0.62789 | 70.819 | 67.029 | 91.886 |
| L5 | 101 | 0.85567 | 0.77483 | 0.72100 | -2965.118 | -2118.329 | -1688.535 |
| L1 | 202 | -0.13306 | -0.01133 | 0.21075 | 41.272 | 4.432 | -132.331 |
| L2 | 202 | 0.86633 | 0.67244 | 0.91080 | -3098.696 | -1372.801 | -3721.465 |
| L3 | 202 | 0.03228 | 0.00170 | 0.02202 | -13.783 | -0.684 | -9.209 |
| L4 | 202 | -0.45617 | -0.90013 | -0.70718 | 83.873 | 97.269 | 94.091 |
| L5 | 202 | 0.91033 | 0.86189 | 0.83852 | -3714.226 | -3042.364 | -2761.955 |
| L1 | 303 | 0.88686 | 0.65686 | 0.78365 | -3372.434 | -1283.803 | -2197.953 |
| L2 | 303 | 0.16917 | 0.23451 | 0.28545 | -96.737 | -155.493 | -213.235 |
| L3 | 303 | 0.05263 | 0.01066 | 0.03642 | -23.433 | -4.356 | -15.683 |
| L4 | 303 | -0.27961 | -0.31729 | -0.54659 | 67.321 | 71.893 | 88.767 |
| L5 | 303 | 0.14183 | -0.22364 | 0.34616 | -76.356 | 59.121 | -299.342 |

L4 uses the ungained field norm for damping. State gain stays at one. With γ = 0 only the product of α scale and dt is identifiable. A separate grid per task and seed deduplicates equal products, then bisects sign changes on 16 disjoint calibration examples. The selected settings carry through all held-out evaluations. A match requires two negative rates. The stress column checks finite L1 and L4 readouts at 2.5× dt on T3.

| Seed | Task | α scale | dt | Fit λ1 | Fit λ4 | Held gap | ≤.05 | ≤.02 | Stress |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | T1 | 8 | 1 | 0.423155 | -0.321137 | 0.722009 | False | False | True |
| 101 | T2 | 8 | 2 | 0.204977 | -0.470379 | 0.496075 | False | False | True |
| 101 | T3 | 8 | 1 | 0.533453 | -0.380790 | 1.192179 | False | False | True |
| 202 | T1 | 8 | 0.5 | -0.055502 | -0.223963 | 0.323110 | False | False | True |
| 202 | T2 | 2 | 0.5 | -0.021775 | -1.084688 | 0.888801 | False | False | True |
| 202 | T3 | 8 | 1 | 0.262949 | -0.509105 | 0.917924 | False | False | True |
| 303 | T1 | 2 | 0.5 | 0.884621 | -0.211782 | 1.166470 | False | False | True |
| 303 | T2 | 8 | 0.5 | 0.675746 | -0.335932 | 0.974147 | False | False | True |
| 303 | T3 | 1 | 0.5 | 0.777730 | -0.334144 | 1.330240 | False | False | True |

### SpinorWY tangents

For a fixed axis n and output s′, the radial field derivative separates into orthogonal components. The squared energies are (dt α)² ‖n × s′‖² and (dt γ)² ‖n × s′‖². The table averages over spins, both blocks, four refinements and the 256 held-out sequences per task. These are local frozen-axis derivatives. The kick test also includes the dependence of the field on state.

| Arm | Seed | Task | Events | Mean ‖v_mer‖² | Mean ‖v_az‖² |
| --- | --- | --- | --- | --- | --- |
| L1 | 101 | T1 | 33,554,432 | 0.0027433516 | 0.10273254 |
| L1 | 101 | T2 | 33,554,432 | 0.0014592414 | 0.048262925 |
| L1 | 101 | T3 | 4,194,304 | 0.0015863732 | 0.10362591 |
| L4 | 101 | T1 | 33,554,432 | 0.015591913 | 0 |
| L4 | 101 | T2 | 33,554,432 | 0.0090036825 | 0 |
| L4 | 101 | T3 | 4,194,304 | 0.0091067506 | 0 |
| L1 | 202 | T1 | 33,554,432 | 0.011308547 | 0.078694927 |
| L1 | 202 | T2 | 33,554,432 | 0.0055810708 | 0.041055056 |
| L1 | 202 | T3 | 4,194,304 | 0.0032181434 | 0.058474168 |
| L4 | 202 | T1 | 33,554,432 | 0.018772046 | 0 |
| L4 | 202 | T2 | 33,554,432 | 0.0091744706 | 0 |
| L4 | 202 | T3 | 4,194,304 | 0.012618094 | 0 |
| L1 | 303 | T1 | 33,554,432 | 0.0022837273 | 0.33034792 |
| L1 | 303 | T2 | 33,554,432 | 0.0010145329 | 0.15077631 |
| L1 | 303 | T3 | 4,194,304 | 0.00096990811 | 0.18550963 |
| L4 | 303 | T1 | 33,554,432 | 0.02624634 | 0 |
| L4 | 303 | T2 | 33,554,432 | 0.017700318 | 0 |
| L4 | 303 | T3 | 4,194,304 | 0.0070620884 | 0 |

## G3 · Quantization and stability

0 OOR across 2,000,299,267,800 audited values. 0 nonfinite observations.

OOR counts compare unrounded values to both storage endpoints. Linear tensors and dynamic Ewald rows use dyadic scales checked directly against both endpoints. Static Ewald uses [−8, 8 − 2⁻¹¹]. Sphere boundaries use signed Q2.14. The Q1.15 spinor has radius R = 1 − 2⁻¹⁴ at initialization and chunk normalization. Intermediate radial growth is limited to R before adding feedback. A half-LSB feedback error still leaves 2⁻¹⁶ below the positive endpoint. Hopf projection is invariant to this positive rescaling before rounding. W8A8 uses 128-wide padded weight groups and dynamic activation scales. The convolution and exit maps use floating-point arithmetic. The audit covers the listed stores only.

| Site | Values | OOR | Nonfinite |
| --- | --- | --- | --- |
| ewald_pow2 | 225,888,436,224 | 0 | 0 |
| ewald_q411 | 677,665,308,672 | 0 | 0 |
| linear | 728,758,006,488 | 0 | 0 |
| pcs_initial | 182,894,592 | 0 | 0 |
| pcs_store | 43,838,865,408 | 0 | 0 |
| sphere | 205,626,064,896 | 0 | 0 |
| w8a8 | 118,339,691,520 | 0 | 0 |

Counts by arm and seed are OOR / audited writes. A dash denotes an absent store.

| Arm | Seed | linear | ewald_q411 | ewald_pow2 | sphere | pcs_initial | pcs_store | w8a8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 0 / 114,666,747,936 | 0 / 126,835,752,960 | 0 / 42,278,584,320 | 0 / 32,365,412,352 | 0 / 19,333,120 | 0 / 7,046,430,720 | 0 / 17,181,902,848 |
| L2 | 101 | 0 / 33,604,127,256 | — | — | 0 / 9,476,259,840 | 0 / 11,354,112 | 0 / 2,063,597,568 | 0 / 6,712,821,760 |
| L3 | 101 | 0 / 7,090,302,720 | — | — | — | — | — | 0 / 2,537,273,344 |
| L4 | 101 | 0 / 42,752,654,576 | 0 / 49,526,341,632 | 0 / 16,508,780,544 | 0 / 13,054,181,376 | 0 / 15,138,816 | 0 / 2,751,463,424 | 0 / 6,301,744,128 |
| L5 | 101 | 0 / 44,805,503,008 | 0 / 49,526,341,632 | 0 / 16,508,780,544 | 0 / 13,646,168,064 | 0 / 15,138,816 | 0 / 2,751,463,424 | 0 / 6,712,821,760 |
| L1 | 202 | 0 / 114,666,747,936 | 0 / 126,835,752,960 | 0 / 42,278,584,320 | 0 / 32,365,412,352 | 0 / 19,333,120 | 0 / 7,046,430,720 | 0 / 17,181,902,848 |
| L2 | 202 | 0 / 33,604,127,256 | — | — | 0 / 9,476,259,840 | 0 / 11,354,112 | 0 / 2,063,597,568 | 0 / 6,712,821,760 |
| L3 | 202 | 0 / 7,090,302,720 | — | — | — | — | — | 0 / 2,537,273,344 |
| L4 | 202 | 0 / 42,752,654,576 | 0 / 49,526,341,632 | 0 / 16,508,780,544 | 0 / 13,054,181,376 | 0 / 15,138,816 | 0 / 2,751,463,424 | 0 / 6,301,744,128 |
| L5 | 202 | 0 / 44,805,503,008 | 0 / 49,526,341,632 | 0 / 16,508,780,544 | 0 / 13,646,168,064 | 0 / 15,138,816 | 0 / 2,751,463,424 | 0 / 6,712,821,760 |
| L1 | 303 | 0 / 114,666,747,936 | 0 / 126,835,752,960 | 0 / 42,278,584,320 | 0 / 32,365,412,352 | 0 / 19,333,120 | 0 / 7,046,430,720 | 0 / 17,181,902,848 |
| L2 | 303 | 0 / 33,604,127,256 | — | — | 0 / 9,476,259,840 | 0 / 11,354,112 | 0 / 2,063,597,568 | 0 / 6,712,821,760 |
| L3 | 303 | 0 / 7,090,302,720 | — | — | — | — | — | 0 / 2,537,273,344 |
| L4 | 303 | 0 / 42,752,654,576 | 0 / 49,526,341,632 | 0 / 16,508,780,544 | 0 / 13,054,181,376 | 0 / 15,138,816 | 0 / 2,751,463,424 | 0 / 6,301,744,128 |
| L5 | 303 | 0 / 44,805,503,008 | 0 / 49,526,341,632 | 0 / 16,508,780,544 | 0 / 13,646,168,064 | 0 / 15,138,816 | 0 / 2,751,463,424 | 0 / 6,712,821,760 |

### Precision deltas by arm and seed

All deltas are mode minus FP32. T2 is single-needle at 1024. T3 is OOD at K4. Accuracy deltas and stability changes use percentage points. Worst loss uses all scored cells except K1 and the two prefix controls. FP32 runs every control. Precision includes all three T1 lengths, single-needle T2 and both T3 splits at all four depths. L1 also includes four- and eight-key precision. L3 lacks recurrent spin stores. L2 and L3 lack persistent banks.

| Arm | Seed | Mode | Δ256 bpb | Δ1024 bpb | ΔT2 pp | ΔT3 pp | Max bpb loss | Max pp loss |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | q115_nearest | +0.0831278 | +0.0772274 | -0.391 | -1.562 | 0.1348550 | 1.953 |
| L1 | 101 | q115_truncate | +0.0779047 | +0.1230068 | +0.000 | -1.562 | 0.1631840 | 1.562 |
| L1 | 101 | w8a8 | +0.1061773 | +0.0600615 | -0.391 | +1.562 | 0.1182986 | 3.125 |
| L1 | 101 | feedback | +0.0741713 | +0.0768377 | +0.000 | -1.562 | 0.0864966 | 1.562 |
| L1 | 101 | row_pow2 | +0.0084230 | +0.0135144 | -0.781 | +0.000 | 0.0246458 | 5.859 |
| L2 | 101 | q115_nearest | +0.0216450 | +0.0064899 | +0.391 | -1.953 | 0.0216450 | 1.953 |
| L2 | 101 | q115_truncate | -0.0014488 | +0.0050879 | -0.391 | -1.172 | 0.0050879 | 2.734 |
| L2 | 101 | w8a8 | +0.0202162 | +0.0280855 | -1.172 | +1.172 | 0.0280855 | 3.125 |
| L2 | 101 | feedback | +0.0064645 | +0.0037245 | +0.781 | -0.391 | 0.0064645 | 2.734 |
| L3 | 101 | q115_nearest | -0.0000038 | -0.0000375 | +0.000 | +0.000 | -0.0000038 | 0.000 |
| L3 | 101 | w8a8 | +0.0019169 | +0.0119414 | -1.953 | +0.391 | 0.0119414 | 2.344 |
| L4 | 101 | q115_nearest | -0.0053535 | -0.0064889 | +0.000 | +0.000 | -0.0053535 | 0.391 |
| L4 | 101 | q115_truncate | -0.0096943 | -0.0076522 | +0.000 | +1.172 | -0.0076522 | 0.391 |
| L4 | 101 | w8a8 | -0.0007375 | -0.0005593 | +0.000 | +0.781 | -0.0004692 | 0.000 |
| L4 | 101 | feedback | -0.0064604 | -0.0044234 | +0.000 | +0.391 | -0.0036405 | 0.000 |
| L4 | 101 | row_pow2 | -0.0044729 | -0.0050054 | +0.000 | +0.000 | -0.0044729 | 0.391 |
| L5 | 101 | q115_nearest | -0.0081073 | -0.1810262 | -0.781 | -0.781 | -0.0081073 | 2.734 |
| L5 | 101 | q115_truncate | -0.0151544 | -0.1423308 | -0.391 | -0.391 | -0.0151544 | 2.344 |
| L5 | 101 | w8a8 | -0.0110385 | -0.0130707 | +0.000 | -0.781 | -0.0110385 | 4.297 |
| L5 | 101 | feedback | -0.0127432 | -0.1915859 | +0.000 | -1.172 | -0.0127432 | 5.469 |
| L5 | 101 | row_pow2 | -0.0124261 | -0.0096730 | +0.391 | +0.391 | -0.0096730 | 4.297 |
| L1 | 202 | q115_nearest | +0.0007959 | -0.0007495 | +0.000 | -0.391 | 0.0007959 | 0.781 |
| L1 | 202 | q115_truncate | +0.0030864 | +0.0016920 | +0.000 | -0.781 | 0.0035817 | 0.781 |
| L1 | 202 | w8a8 | -0.0001703 | +0.0001445 | +0.000 | +0.781 | 0.0001445 | 4.688 |
| L1 | 202 | feedback | +0.0019262 | -0.0005301 | +0.000 | +0.000 | 0.0019262 | 0.781 |
| L1 | 202 | row_pow2 | +0.0005720 | +0.0004606 | +0.391 | -0.391 | 0.0005968 | 0.781 |
| L2 | 202 | q115_nearest | -0.0019028 | +0.0013855 | -1.172 | +0.391 | 0.0013855 | 1.562 |
| L2 | 202 | q115_truncate | +0.0019180 | +0.0024050 | +0.000 | +1.562 | 0.0024050 | 1.172 |
| L2 | 202 | w8a8 | -0.0178078 | -0.0143722 | +0.391 | +0.391 | -0.0143722 | 0.781 |
| L2 | 202 | feedback | +0.0059451 | +0.0027737 | -1.172 | +0.781 | 0.0059451 | 1.562 |
| L3 | 202 | q115_nearest | +0.0000107 | +0.0000248 | +0.000 | -0.391 | 0.0000272 | 0.391 |
| L3 | 202 | w8a8 | +0.0068607 | +0.0342792 | -0.781 | -0.781 | 0.0342792 | 2.734 |
| L4 | 202 | q115_nearest | +0.0007244 | -0.0049569 | -1.562 | +0.000 | 0.0010126 | 1.562 |
| L4 | 202 | q115_truncate | +0.0119363 | +0.0075390 | -1.562 | -0.391 | 0.0119363 | 1.562 |
| L4 | 202 | w8a8 | +0.0004217 | -0.0000715 | -0.391 | +0.391 | 0.0006233 | 0.391 |
| L4 | 202 | feedback | +0.0023637 | +0.0005992 | -1.562 | +0.000 | 0.0023637 | 1.562 |
| L4 | 202 | row_pow2 | +0.0011028 | +0.0015568 | +0.000 | +0.000 | 0.0050962 | 0.000 |
| L5 | 202 | q115_nearest | +0.0116494 | +0.0138219 | +0.000 | -5.469 | 0.0138219 | 12.109 |
| L5 | 202 | q115_truncate | +0.0154041 | -0.0047935 | +0.391 | -4.688 | 0.0154041 | 16.016 |
| L5 | 202 | w8a8 | +0.0240198 | -0.0047192 | +1.953 | -0.391 | 0.0240198 | 20.312 |
| L5 | 202 | feedback | +0.0158197 | +0.0080364 | +0.000 | -6.250 | 0.0158197 | 7.031 |
| L5 | 202 | row_pow2 | +0.0089679 | +0.0039432 | +0.000 | -5.859 | 0.0089679 | 5.859 |
| L1 | 303 | q115_nearest | +0.0251026 | +0.0190956 | -1.953 | +0.781 | 0.0251026 | 2.344 |
| L1 | 303 | q115_truncate | +0.0161540 | +0.0139457 | -1.562 | +0.781 | 0.0165722 | 7.031 |
| L1 | 303 | w8a8 | +0.0230553 | +0.0142979 | -0.391 | +2.344 | 0.0230553 | 1.953 |
| L1 | 303 | feedback | +0.0121268 | +0.0034121 | -1.172 | -1.172 | 0.0121268 | 7.422 |
| L1 | 303 | row_pow2 | +0.0202073 | +0.0061886 | +0.000 | -1.172 | 0.0202073 | 4.688 |
| L2 | 303 | q115_nearest | +0.0016297 | +0.0008761 | +0.000 | +0.000 | 0.0016297 | 0.391 |
| L2 | 303 | q115_truncate | +0.0033461 | +0.0019204 | +0.000 | +0.000 | 0.0033461 | 0.391 |
| L2 | 303 | w8a8 | +0.0000774 | -0.0002287 | +0.000 | +0.000 | 0.0001486 | 0.781 |
| L2 | 303 | feedback | +0.0005070 | +0.0016163 | +0.000 | +0.000 | 0.0016163 | 0.000 |
| L3 | 303 | q115_nearest | +0.0000062 | -0.0000052 | +0.000 | +0.000 | 0.0000062 | 0.000 |
| L3 | 303 | w8a8 | +0.0033853 | +0.0070595 | -0.391 | +0.391 | 0.0070595 | 1.562 |
| L4 | 303 | q115_nearest | +0.0140217 | +0.0108411 | +0.391 | +0.000 | 0.0144758 | 0.000 |
| L4 | 303 | q115_truncate | +0.0309221 | +0.0315361 | +0.781 | +0.000 | 0.0332711 | 0.000 |
| L4 | 303 | w8a8 | +0.0005521 | +0.0001830 | -1.172 | +0.391 | 0.0005521 | 1.172 |
| L4 | 303 | feedback | +0.0127608 | +0.0126617 | +0.000 | +0.000 | 0.0127608 | 0.000 |
| L4 | 303 | row_pow2 | +0.0109347 | +0.0132090 | -0.391 | +0.000 | 0.0135044 | 0.391 |
| L5 | 303 | q115_nearest | +0.0006927 | -0.0025412 | -0.391 | -0.781 | 0.0006927 | 0.781 |
| L5 | 303 | q115_truncate | +0.0027245 | +0.0006673 | +0.000 | -0.781 | 0.0027245 | 1.172 |
| L5 | 303 | w8a8 | -0.0002838 | -0.0004905 | +0.000 | +0.391 | -0.0002831 | 0.781 |
| L5 | 303 | feedback | +0.0016558 | -0.0019468 | +0.000 | -0.781 | 0.0016558 | 0.781 |
| L5 | 303 | row_pow2 | +0.0008403 | +0.0010205 | +0.391 | -0.391 | 0.0010205 | 0.781 |

### Stability at n = 256

Each entry averages the three paired within-mode changes from K4 in percentage points. The JSON includes every seed. A single changed prediction shifts a seed by 0.390625 pp.

| Arm | Mode | ID K8 | ID K12 | OOD K8 | OOD K12 |
| --- | --- | --- | --- | --- | --- |
| L1 | fp32 | -3.125 | -2.474 | -0.391 | -0.521 |
| L1 | q115_nearest | -4.297 | -4.557 | -0.260 | +1.302 |
| L1 | q115_truncate | -1.432 | -3.255 | +2.083 | +1.042 |
| L1 | w8a8 | -1.823 | -0.260 | -1.953 | -1.172 |
| L1 | feedback | -5.729 | -5.990 | -0.911 | +1.172 |
| L1 | row_pow2 | -4.167 | -7.292 | +0.391 | +0.781 |
| L2 | fp32 | +0.260 | -0.911 | -0.521 | +0.130 |
| L2 | q115_nearest | +2.083 | +0.130 | +0.521 | -0.260 |
| L2 | q115_truncate | +0.130 | -0.391 | -0.781 | -0.651 |
| L2 | w8a8 | +0.391 | +0.651 | +0.130 | -0.781 |
| L2 | feedback | +2.604 | -0.130 | -0.521 | -1.432 |
| L3 | fp32 | -2.474 | -3.646 | +0.651 | +1.432 |
| L3 | q115_nearest | -2.474 | -3.646 | +0.781 | +1.562 |
| L3 | w8a8 | -1.562 | -1.302 | +1.172 | +0.781 |
| L4 | fp32 | +0.521 | +0.521 | +1.953 | +1.823 |
| L4 | q115_nearest | +0.911 | +0.911 | +2.604 | +2.344 |
| L4 | q115_truncate | +0.260 | +0.260 | +1.562 | +1.953 |
| L4 | w8a8 | +1.042 | +1.302 | +1.823 | +1.823 |
| L4 | feedback | +0.391 | +0.391 | +2.604 | +2.083 |
| L4 | row_pow2 | +0.911 | +0.911 | +2.865 | +2.214 |
| L5 | fp32 | +0.000 | +1.302 | +2.344 | +1.302 |
| L5 | q115_nearest | -3.385 | -1.693 | +3.646 | +2.344 |
| L5 | q115_truncate | -1.432 | -4.297 | +2.995 | +2.214 |
| L5 | w8a8 | +1.693 | -1.042 | +2.083 | +1.042 |
| L5 | feedback | -3.646 | -0.651 | +3.516 | +5.990 |
| L5 | row_pow2 | -1.562 | +1.432 | +3.646 | +3.516 |

### Live R_stick

An eligible component had a nonzero previous code and a changed candidate before feedback. The numerator counts unchanged final codes among these writes. Counts pool the 12 trained spin models. L1 contributes additional multi-key trials. Metric differences average paired checkpoint deltas.

- q115_nearest stuck on 42,768,858/11,459,325,134 eligible writes (0.373223%, +0.000000 pp vs nearest). Paired Δ1024 +0.0000000 bpb and Δrecall +0.000 pp.
- q115_truncate stuck on 35,107,683/11,454,960,083 eligible writes (0.306485%, -0.066739 pp vs nearest). Paired Δ1024 +0.0082541 bpb and Δrecall +0.228 pp.
- feedback stuck on 38,850,157/11,459,444,876 eligible writes (0.339023%, -0.034200 pp vs nearest). Paired Δ1024 -0.0018999 bpb and Δrecall +0.195 pp.

The scalar control on 2,868,903,936 nearest-mode rates retained codes 1 and 2 on 652,883,729 and 204,642,011 trials under nearest-even, and 0 and 0 under truncation.

## G4 · Long-range recall and hierarchical reasoning

T2 uses 256 sequences per condition at length 1024. Permutation shuffles the first 44 bytes between rows. Decoy independently redraws written values. Both preserve the query and old target of the single-needle set. Chance is 6.25%. A small drift in byte loss cannot establish prefix memory. T3 balances XOR and mod-5 addition with 128 examples each. The chance average is 35.0%. Depths 1–4 are in distribution and 5–8 are held out.

The Ewald bias is −4. At a zero input logit before bias, the isotropic distractor model predicts (1 − sigmoid(−4)/32)⁹⁶⁰ = 58.29% retention. The dyadic approximation β = 1/64 gives (2047/2048)⁹⁶⁰ = 62.57%. Neither predicts a measured retention rate for trained keys.

| Arm | Seed | 1 key | 4 keys | 8 keys | Perm | Decoy | 1 − perm pp | 1 − decoy pp |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 6.250% | 5.078% | 6.641% | 5.859% | 5.078% | +0.391 | +1.172 |
| L2 | 101 | 7.031% | 7.031% | 9.375% | 6.641% | 7.031% | +0.391 | +0.000 |
| L3 | 101 | 36.719% | 26.562% | 16.406% | 8.594% | 6.641% | +28.125 | +30.078 |
| L4 | 101 | 7.812% | 6.250% | 5.078% | 7.812% | 7.812% | +0.000 | +0.000 |
| L5 | 101 | 7.812% | 5.469% | 6.641% | 8.203% | 8.203% | -0.391 | -0.391 |
| L1 | 202 | 5.078% | 8.203% | 6.641% | 5.469% | 5.078% | -0.391 | +0.000 |
| L2 | 202 | 7.031% | 7.031% | 5.859% | 7.031% | 6.250% | +0.000 | +0.781 |
| L3 | 202 | 28.516% | 18.750% | 16.797% | 5.859% | 6.250% | +22.656 | +22.266 |
| L4 | 202 | 6.250% | 4.688% | 5.078% | 6.250% | 6.250% | +0.000 | +0.000 |
| L5 | 202 | 5.078% | 6.641% | 5.469% | 6.250% | 6.641% | -1.172 | -1.562 |
| L1 | 303 | 6.641% | 7.422% | 6.641% | 7.422% | 7.422% | -0.781 | -0.781 |
| L2 | 303 | 6.250% | 6.641% | 6.250% | 6.250% | 6.250% | +0.000 | +0.000 |
| L3 | 303 | 26.172% | 18.359% | 19.141% | 6.641% | 5.859% | +19.531 | +20.312 |
| L4 | 303 | 7.422% | 12.891% | 11.328% | 7.031% | 4.297% | +0.391 | +3.125 |
| L5 | 303 | 6.641% | 7.422% | 5.469% | 6.641% | 6.641% | +0.000 | +0.000 |

| Arm | Seed | ID K4 | OOD K1 | OOD K4 | OOD K8 | OOD K12 | K4 − chance pp |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 42.188% | 33.984% | 32.031% | 33.203% | 33.203% | -2.969 |
| L2 | 101 | 31.250% | 29.688% | 37.891% | 36.719% | 37.891% | +2.891 |
| L3 | 101 | 45.703% | 32.812% | 30.859% | 33.203% | 34.766% | -4.141 |
| L4 | 101 | 36.328% | 31.641% | 33.203% | 33.203% | 33.203% | -1.797 |
| L5 | 101 | 32.422% | 33.984% | 37.891% | 37.891% | 37.500% | +2.891 |
| L1 | 202 | 44.531% | 30.469% | 40.234% | 37.891% | 38.281% | +5.234 |
| L2 | 202 | 35.156% | 34.375% | 32.812% | 32.422% | 33.203% | -2.188 |
| L3 | 202 | 54.297% | 37.109% | 38.281% | 38.672% | 37.500% | +3.281 |
| L4 | 202 | 35.156% | 34.766% | 33.984% | 34.766% | 34.766% | -1.016 |
| L5 | 202 | 39.844% | 35.938% | 35.547% | 39.453% | 37.109% | +0.547 |
| L1 | 303 | 41.016% | 34.375% | 33.203% | 33.203% | 32.422% | -1.797 |
| L2 | 303 | 35.938% | 34.375% | 34.375% | 34.375% | 34.375% | -0.625 |
| L3 | 303 | 59.766% | 34.375% | 34.766% | 33.984% | 35.938% | -0.234 |
| L4 | 303 | 45.312% | 32.422% | 33.594% | 38.672% | 38.281% | -1.406 |
| L5 | 303 | 32.031% | 34.375% | 44.141% | 47.266% | 46.875% | +9.141 |

## Exit control

Trained L5 linear condition numbers in seed order were 1.51608, 1.44233, 1.64720.

L1 applies Cayley rotations at readout. L5 applies twelve unconstrained 4×4 maps repeated four times across the workspace and reprojects triples onto the sphere inside each loop. Both exits have 192 parameters. The condition number and determinant describe the full linear part before projection. Differences are L1 minus L5. A negative bpb difference favors L1.

| Seed | κ L1 | κ L5 | det L5 | Δ256 | Δ1024 | ΔT2 pp | ΔOOD K4 pp | ΔOOD K12 pp |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | 1.00000006 | 1.516084 | 0.001386501 | -2.495618 | -7.109323 | -1.562 | -5.859 | -4.297 |
| 202 | 1.00000006 | 1.442329 | 0.001182748 | -10.776343 | -10.763646 | +0.000 | +4.688 | +1.172 |
| 303 | 1.00000006 | 1.647195 | 0.001501429 | +8.851144 | +8.829390 | +0.000 | -10.938 | -14.453 |

## G5 · Throughput, energy and cleanup

NVML measured 78.74 W and 26.5222 Wh over 12,102 samples, including 17.9573 Wh in training windows. Peak board memory was 1461 MiB.

Teardown measured 0 B allocated and 0 B reserved in PyTorch. NVML went from 2 to 2 MiB with 0 compute processes left.

The guard used 12 GiB minimum host memory, idle GPU 0, a 50 MiB idle threshold and a 1,350 s timeout. Training windows exclude batch construction, graph setup and evaluation. Gross board power was sampled every 100 ms via nvidia-smi and integrated by trapezoids with nearest endpoint extension. The VRAM column is sampled board usage. Reserved is the allocator high-water mark. Finite checks include loss, gradient norm, final weights, evaluated states, margins and audited candidates.

| Arm | Mean W | Mean mJ/tok | Mean tok/J | Mean Wh/run | Max board MiB |
| --- | --- | --- | --- | --- | --- |
| L1 | 79.122 | 0.400587 | 2496.3 | 1.09387 | 1397 |
| L2 | 79.503 | 0.357378 | 2798.2 | 0.97588 | 1301 |
| L3 | 79.618 | 0.438819 | 2278.8 | 1.19827 | 1161 |
| L4 | 79.386 | 0.409130 | 2444.2 | 1.11720 | 1409 |
| L5 | 79.237 | 0.586138 | 1706.1 | 1.60055 | 1461 |

| Arm | Seed | Updates | s | tok/s | VRAM MiB | Reserved MiB | W | mJ/tok | tok/J | Wh | OOR | NaN/Inf |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | 101 | 1200 | 49.828 | 197,288.3 | 1391 | 1102.0 | 79.06 | 0.400736 | 2495.41 | 1.094275 | 0 | 0 |
| L2 | 101 | 1200 | 44.265 | 222,078.2 | 1297 | 1006.0 | 79.56 | 0.358238 | 2791.44 | 0.978228 | 0 | 0 |
| L3 | 101 | 1200 | 54.197 | 181,384.0 | 1161 | 866.0 | 79.66 | 0.439166 | 2277.04 | 1.199217 | 0 | 0 |
| L4 | 101 | 1200 | 50.654 | 194,070.9 | 1405 | 1110.0 | 79.05 | 0.407334 | 2454.99 | 1.112294 | 0 | 0 |
| L5 | 101 | 1200 | 72.778 | 135,074.7 | 1461 | 1166.0 | 79.27 | 0.586835 | 1704.06 | 1.602450 | 0 | 0 |
| L1 | 202 | 1200 | 49.752 | 197,587.8 | 1397 | 1102.0 | 79.20 | 0.400854 | 2494.68 | 1.094598 | 0 | 0 |
| L2 | 202 | 1200 | 44.136 | 222,730.2 | 1301 | 1006.0 | 79.48 | 0.356829 | 2802.46 | 0.974380 | 0 | 0 |
| L3 | 202 | 1200 | 54.173 | 181,464.1 | 1161 | 866.0 | 79.60 | 0.438653 | 2279.71 | 1.197816 | 0 | 0 |
| L4 | 202 | 1200 | 50.660 | 194,047.9 | 1409 | 1114.0 | 79.56 | 0.409996 | 2439.05 | 1.119563 | 0 | 0 |
| L5 | 202 | 1200 | 72.650 | 135,311.1 | 1461 | 1166.0 | 79.21 | 0.585367 | 1708.33 | 1.598441 | 0 | 0 |
| L1 | 303 | 1200 | 49.732 | 197,666.2 | 1397 | 1102.0 | 79.10 | 0.400172 | 2498.93 | 1.092735 | 0 | 0 |
| L2 | 303 | 1200 | 44.167 | 222,575.5 | 1301 | 1006.0 | 79.47 | 0.357068 | 2800.58 | 0.975034 | 0 | 0 |
| L3 | 303 | 1200 | 54.173 | 181,462.8 | 1161 | 866.0 | 79.60 | 0.438637 | 2279.79 | 1.197773 | 0 | 0 |
| L4 | 303 | 1200 | 50.675 | 193,987.3 | 1409 | 1114.0 | 79.55 | 0.410060 | 2438.67 | 1.119736 | 0 | 0 |
| L5 | 303 | 1200 | 72.728 | 135,167.0 | 1461 | 1166.0 | 79.24 | 0.586214 | 1705.86 | 1.600754 | 0 | 0 |

## Phase A and Track E

The three isolated CPU variants passed 3 of 3 times. GPU parity covered 86 short and 24 long checks with maximum errors 1.8328e-06 and 2.8044e-06. The largest eager vs graph difference was 0. The 10-update L1 benchmark reached 201,775.6 tok/s. Peak board memory was 2459 MiB. Phase A cleanup verified = True.

Track E uses deterministic fixtures. Streaming carries include three prior inputs per block and loop.

| Probe | Test | Result | Evidence |
| --- | --- | --- | --- |
| E0 | Zero bank rollback | PASS | Exact replay, max logit gap 2.20537e-06 |
| E1 | Decaying bank rollback | PASS | Exact replay, max logit gap 2.32458e-06 |
| E2 | Static-key read order | PASS | Overwrite exact, wrong order detected |
| E3 | Quantized carry rollback | PASS | Exact replay, max logit gap 0.000718758 |
| E4 | Rounding control at q = 4/5 | PASS | Nearest keeps −2…2, truncation reaches zero |
| E5 | Moving-field convergence | PASS | 0.00252552, 0.0001615, 1.01527e-05 |

## Decision rules

The Stage-1C cutoffs apply unless the Stage-2 budget supersedes them. Promotion requires all seeds and Track E.

- G1 allows at most 0.08 bpb tax at 256 and requires at least 0.15 bpb advantage at 1024. The direct both-length comparison is reported separately.
- G2 requires all three contracting matches per seed at 0.05, finite stress and either 5 pp OOD K12 gain or 0.03 bpb long-context gain.
- G3 requires zero OOR on all arms and L1 losses at most 0.01 bpb and 0.5 pp on scored precision cells.
- G4 requires L1 single-key ≥95%, four-key ≥80%, L2 single-key ≤15% and each L1 null ≤10%.
- G5 requires 1,200 updates within 75 s per training window, ≥60K tok/s across arms, ≥150K on L1, ≤2.5 GiB, finite checks, verified teardown and ≤1,100 s overall.
- Exit control requires a non-isometric L5 map, L1 K12 OOD gains ≥5 pp over L5 and ≥3 pp over its own K4, and ≤1 pp ID loss against L5 at K4 or across L1 depths.

A complete schedule is falsified by any legacy hard failure. Byte thresholds are a 256 tax above 0.15 bpb or any 1024 loss against RoPE. Recall thresholds are below 85%, decoy above 15% or a lead below 50 pp over L2. Precision losses above 0.05 bpb or 2 pp and T3 stability losses above 3 pp also qualify. The phase test applies only when all three tasks match and requires more than 1.5 pp average K8/K12 OOD gain. A missed promotion threshold without a hard failure or an incomplete schedule gives PARTIAL.

| Seed | Missed promotion gates | Hard failures | Unmatched phase |
| --- | --- | --- | --- |
| 101 | G1, G2, G3, G4, G5, exit_control | bytes, recall, precision | True |
| 202 | G2, G3, G4, G5, exit_control | recall, precision, stability | True |
| 303 | G1, G2, G3, G4, G5, exit_control | bytes, recall, precision, stability | True |

[Raw measurements and reductions](STAGE2_VERDICT.json) · [Coordinator receipt](../CRYSTALSPINOR_V0_STAGE2_RECEIPT.md)
