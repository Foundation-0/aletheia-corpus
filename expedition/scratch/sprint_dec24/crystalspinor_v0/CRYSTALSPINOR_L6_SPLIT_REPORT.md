# CrystalSpinor-1 L6 split-channel hypothesis test

**Both targets met on average.** L6 minus L4 on the recall gap was +47.917 pp. L6 minus L2 on T3 OOD was +20.703 pp.

**Two of three seeds cleared both targets.** The recall gaps for 101, 202 and 303 were +96.0938, +91.0156, +1.5625 pp. Seed 303 reached 99.22% T3 OOD while its R1 was only 8.98%.

Against RoPE, L6 changed 1024 bpb by -0.9176, the recall gap by +57.943 pp and T3 OOD by +58.203 pp.

RTX 3080 Laptop GPU · seeds 101, 202, 303 · 1,200 updates each · 29,491,200 new train tokens · 813,700 parameters · $0 cloud

## Matched comparison

Three-seed FP32 means at K=4. Δ1024 is 1024 minus 256 bpb. Gap is R1 minus Perm. Max ‖g‖ is the worst pre-clip norm.

| Arm | tok/s | 256 bpb | 1024 bpb | Δ1024 | R1 | Perm | Decoy | Gap pp | T3 OOD | λ | OOR | NaN/Inf | Max ‖g‖ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L3 RoPE | 300,440 | 2.9009 | 3.8416 | +0.94074 | 12.89% | 7.94% | 5.99% | +4.948 | 35.29% | +0.0350 | 0 | 0 | 11.166 |
| L4 | 183,667 | 2.7634 | 2.7684 | +0.00500 | 22.40% | 7.42% | 6.25% | +14.974 | 36.46% | -0.8297 | 0 | 0 | 8.976 |
| L2 | 208,501 | 2.9044 | 2.8926 | -0.01179 | 6.77% | 6.77% | 6.77% | +0.000 | 72.79% | -0.6253 | 0 | 0 | 22.675 |
| L1 | 186,556 | 2.8548 | 2.8528 | -0.00197 | 5.99% | 6.77% | 6.25% | -0.781 | 39.71% | -0.8461 | 0 | 0 | 17.446 |
| **L6 Split-Channel** | 143,625 | 2.9219 | 2.9240 | +0.00210 | 69.27% | 6.38% | 6.77% | +62.891 | 93.49% | -0.7937 | 0 | 0 | 17.093 |

The joint criterion requires both three-seed means to reach their respective unrounded archived targets. The four controls use the original Stage-2B measurements. That campaign was marked PARTIAL after its teardown failed. Its 147,456,000 tokens covered 15 runs. Each arm used 29,491,200 tokens.

L6 averaged 68.88% on four bindings and 68.75% on eight. The cost relative to L4 was +0.1585 bpb at 256 and +0.1556 bpb at 1024. Training throughput was 78.2% of L4.

## Seed variation

| Seed | tok/s | 256 bpb | 1024 bpb | Δ1024 | R1 | Perm | Decoy | Gap pp | T3 OOD | λ | Max ‖g‖ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | 143,439 | 2.9552 | 2.9558 | +0.00060 | 100.00% | 3.91% | 6.64% | +96.094 | 81.25% | -0.5903 | 17.093 |
| 202 | 143,656 | 2.9325 | 2.9465 | +0.01399 | 98.83% | 7.81% | 6.64% | +91.016 | 100.00% | -0.7608 | 13.954 |
| 303 | 143,781 | 2.8779 | 2.8696 | -0.00830 | 8.98% | 7.42% | 7.03% | +1.562 | 99.22% | -1.0299 | 5.830 |

| Seed | Gap vs L4 pp | T3 vs L2 pp | R4 | R8 | T3 ID | OOD parity | OOD mod 5 | OOD K8 | OOD K12 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | +74.609 | +7.031 | 100.00% | 100.00% | 85.55% | 62.50% | 100.00% | 81.25% | 81.25% |
| 202 | +74.219 | +10.156 | 99.61% | 98.83% | 100.00% | 100.00% | 100.00% | 98.83% | 98.83% |
| 303 | -5.078 | +44.922 | 7.03% | 7.42% | 100.00% | 99.22% | 99.22% | 99.22% | 99.22% |

L6 sample standard deviations were 53.172 pp for the gap and 10.607 pp for T3 OOD. With three seeds, these comparisons are descriptive. Chance accuracy is 6.25% on recall and 35% on balanced T3. The expected gap under chance is zero.

### When recall diverged

Seed 303 already had high loss on the 256-token training task. In its final 50 T2 updates, mean loss was 2.768 nats, close to the uniform predictor’s 2.773. The other two seeds reached 0.245 and 0.841. This points to a failure to learn recall within the training budget. The longer evaluation context alone cannot explain the difference.

| Seed | T2 1–50 | T2 51–100 | T2 101–150 | T2 151–200 | T2 201–250 | T2 251–300 | T2 301–350 | T2 351–400 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | 2.8272 | 2.8082 | 2.7751 | 2.6689 | 2.5767 | 1.9064 | 0.4083 | 0.2445 |
| 202 | 2.8244 | 2.8080 | 2.8002 | 2.7898 | 2.7648 | 2.6308 | 1.7570 | 0.8415 |
| 303 | 2.8312 | 2.8068 | 2.7980 | 2.7916 | 2.7872 | 2.7808 | 2.7752 | 2.7678 |

The columns group consecutive sets of 50 T2 updates. The paired permutation left 1, 3 and 1 prefixes unchanged. Decoy redraws preserved 17, 19 and 9 answers. The controls kept the suffix and labels identical to the original R1 examples.

## What the split tests

Both fields read the same frozen token anchor within the loop. Each branch owns 32 spheres and reads only its 96 recurrent coordinates. The block adds the two outputs on disjoint coordinates, equivalent to concatenation. The shared output head sums their logit contributions. Both paths receive gradients from the same loss. This tests one implementation of a split and cannot identify a unique cause of the Stage-2B differences.

A uses two 32-key, 48-value Ewald heads. Its gamma is constructed as exact zeros. Key taps start at [1, 0], query/value taps at [0, 1] and beta bias at −2. The read contributes to A’s field and directly to its residual with an identity-initialized projection, gain 0.8 and per-triple cap 0.70. B uses 2 tanh(raw / 2), an independent Hopf image and its own SO(3) rotation. It has no Ewald operation. The archived L2 control retained a token-local projection even though it had no persistent bank.

Each branch uses a 264-sphere mixer to match trainable capacity. L3 815,808, L4 822,908, L2 822,600, L1 822,600, L6 813,700. The default B field bias gave positive initial λ (+0.293, +0.491, +0.350) in CPU calibration. Before training, the private B bias was initialized from a zero-mean normal with standard deviation 0.5 to replace the scale of the missing reciprocal offset. This choice used the initialization probe only.

The largest learned mixer gate was 0.225332 (cap 0.35). The largest effective absolute tap sum was 0.99999964 (cap 1). The worst component of RᵀR − I at the B exits was 1.19e-07.

## Schedule and controls

All three full training SHA-256 digests matched Stage-2B for the same seed, as did the WikiText-2 split hashes. The imported generator cycles T1, T2 and T3 for 400 updates each. Each update uses 32 × 256 tokens in a single microbatch with four refinements. T2 packs eight queries and T3 packs eight expressions per training row. AdamW uses cosine decay from 0.003, weight decay 0.01 and unit norm clipping.

Each evaluation uses 256 held-out examples per case. T1 uses paired 256/1024-byte windows. T2 uses 1024-token sequences with one, four or eight bindings. Perm shuffles the first 44 tokens between records. Decoy redraws the bound values and keeps the original labels. T3 uses 32-token slots with depths 1–4 in distribution and 5–8 out of distribution, scored at K = 1, 4, 8, 12.

## Contraction and isolation

Mean λ for total / A / B was -0.7937 / -0.8608 / -0.9385.

Step zero uses 16 T1 calibration windows. Final λ uses 256 held-out rows per task. After four refinements the protocol applies a 0.01-radian tangent kick and measures recovery over four more refinements. A and B restrict both distances to their own coordinates for that same kick. Squared gains are pooled before taking log gain divided by four. The total pools coordinates before the log.

| Seed | Task | Init CPU | Init GPU | λ total | λ A | λ B |
| --- | --- | --- | --- | --- | --- | --- |
| 101 | T1 | -0.950728 | -0.950702 | -0.69746 | -0.66585 | -0.73988 |
| 101 | T2 | — | — | -0.47701 | -0.39039 | -1.45294 |
| 101 | T3 | — | — | -0.59641 | -1.14806 | -0.51053 |
| 202 | T1 | -1.158303 | -1.158253 | -0.53780 | -0.45893 | -0.80214 |
| 202 | T2 | — | — | -0.83417 | -0.76197 | -1.02440 |
| 202 | T3 | — | — | -0.91043 | -1.01312 | -0.85483 |
| 303 | T1 | -0.756707 | -0.756687 | -0.50525 | -0.45548 | -0.58920 |
| 303 | T2 | — | — | -1.65027 | -1.70248 | -1.61355 |
| 303 | T3 | — | — | -0.93420 | -1.15088 | -0.85912 |

Three CPU modes and E0–E5 passed. Changing B’s gamma left A’s keys, queries and reads bit-exact. The audit found 0 OOR in 547,260,659,364 audited values and 0 nonfinite observations.

The CPU tests used CUDA hidden under `-I -B`, `-I -O -B` and `-I -B -W error`. Their JSON results matched exactly. The 86 scan checks had maximum error 3.1e-06. The maximum step-zero CPU/GPU λ difference was 4.98e-05. No bare assertions were found in the model, runner or CPU test.

In both single-event tests, autograd found no path from A’s key, query or read to B’s gamma parameters. A unit change to the gamma bias changed B’s output by 0.7225 and 0.6428 at maximum. Disabling the bank left B unchanged. A also stayed bit-exact after four FP32 refinements.

| Control | GPU | Evidence |
| --- | --- | --- |
| E0 | PASS | Bank off, maximum replay logit error 9.54e-07 |
| E1 | PASS | Decay 0.85, maximum error 7.15e-07 |
| E2 | PASS | Exact static overwrite and read-before-write detection |
| E3 | PASS | Grid replay, maximum error 0.000264 |
| E4 | PASS | Nearest retains all five fixture codes and truncation ends at zero |
| E5 | PASS | Moving-field errors 0.00253 → 0.000161 → 1.02e-05 |

## Precision and exposure to rounding

The Q1.15 variants share direct signed-endpoint power-of-two Linear stores, Q2.14 spheres, Q4.11 Ewald writes and PCS radius 1 − 2⁻¹⁴. The FP32 controls and reduced-precision cases follow L2/L4. Each reduced-precision mode covers both byte lengths, R1 and the full T3 depth sweep. Signed changes are mode minus FP32. Worst loss is the largest accuracy drop across seeds, R1 and T3 at K ≥ 4. Live R_stick pools nonzero prior codes whose raw candidate changed but stored code did not.

| Mode | δ256 bpb | δ1024 bpb | δR1 pp | δT3 OOD pp | Worst loss pp | Stuck | Eligible | R_stick |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| q115_nearest | +0.005238 | +0.005218 | -0.130 | +0.000 | 0.781 | 15,071,056 | 3,915,155,921 | 0.38494% |
| q115_truncate | +0.013352 | +0.013520 | -0.130 | -0.130 | 0.781 | 11,702,141 | 3,907,763,941 | 0.29946% |
| feedback | +0.005652 | +0.005657 | -0.130 | +0.000 | 0.781 | 13,881,870 | 3,915,318,112 | 0.35455% |
| w8a8 | +0.000056 | +0.000103 | -0.391 | -0.260 | 0.781 | — | — | — |

Zero out-of-range writes did not ensure identical predictions. Truncation raised mean 1024 bpb by 0.01352. The largest accuracy loss of 0.781 pp is two examples in 256. Both exceed the original Stage-2B precision tolerances of 0.01 bpb and 0.5 pp, respectively.

| Store group | Values | OOR | NaN/Inf |
| --- | --- | --- | --- |
| sphere | 100,991,287,296 | 0 | 0 |
| linear | 245,078,573,220 | 0 | 0 |
| ewald_q411 | 141,331,267,584 | 0 | 0 |
| pcs_initial | 42,467,328 | 0 | 0 |
| pcs_store | 11,777,605,632 | 0 | 0 |
| w8a8 | 48,039,458,304 | 0 | 0 |

Counts describe the evaluated stores. The absence of observed saturation is an empirical result on these sequences. The JSON retains individual pre-store peaks, residuals, rounding-code counts and denominators.

## Precision and training energy across arms

Energy sums the three training windows per arm. Power and mJ/token are seed means. The δ columns measure 1024 bpb relative to the same arm in FP32. N, T and F denote nearest, truncate and feedback. A dash indicates an unavailable or inapplicable PCS measurement. Live rates pool the cases audited per arm, which include extra multi-key cases for L1.

| Arm | W | Wh | mJ/token | δN | δT | δF | δW8A8 | Stuck N | Stuck T | Stuck F |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| L3 RoPE | 79.46 | 2.1665 | 0.2645 | +0.00001 | — | — | +0.00742 | — | — | — |
| L4 | 79.34 | 3.5387 | 0.4320 | +0.01355 | +0.03640 | +0.01483 | +0.00034 | 0.4116% | 0.3175% | 0.3971% |
| L2 | 79.44 | 3.1210 | 0.3810 | +0.00073 | +0.00209 | +0.00078 | +0.00013 | 0.5927% | 0.4255% | 0.4940% |
| L1 | 79.19 | 3.4776 | 0.4245 | -0.00020 | +0.00046 | -0.00019 | +0.00031 | 0.1504% | 0.1313% | 0.1463% |
| **L6 Split-Channel** | 79.26 | 4.5205 | 0.5518 | +0.00522 | +0.01352 | +0.00566 | +0.00010 | 0.3849% | 0.2995% | 0.3546% |

## Power and teardown

367.8 s wall, NVML peak 1679 MiB, 75.87 W mean, 7.682 Wh including evaluation, 0.9377 mJ per train token.

| Seed | Setup s | Train s | Samples | Mean W | Train Wh | mJ/token | tok/J | Peak MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 101 | 15.93 | 68.53 | 684 | 79.24 | 1.5084 | 0.5524 | 1810.3 | 1677 |
| 202 | 0.34 | 68.43 | 683 | 79.26 | 1.5067 | 0.5518 | 1812.4 | 1679 |
| 303 | 0.35 | 68.37 | 682 | 79.27 | 1.5055 | 0.5513 | 1813.9 | 1679 |

NVML sampled gross board power approximately every 100 ms. The trapezoidal integral used 3,638 samples over 364.50 s with peak 80.43 W. The three training windows used 4.5205 Wh in 205.33 s. Throughput excludes graph setup and evaluation.

Teardown measured 0 B allocated and 0 B reserved before worker exit. NVML 2 → 2 MiB (0 MiB change), 0 compute PIDs.

After the final evaluation and garbage collection, allocated bytes were 0 before compiler reset and 0 after reset. The cleanup explicitly drops generated module references and compiler caches (0 live module tensor attributes detected), then collects garbage, synchronizes and empties the CUDA allocator. The parent checks absolute NVML usage below 50 MiB and no compute processes after worker exit. The archived Stage-2B measurements alone cannot identify the owner of its 512-byte allocation.

## Artifacts

[Measurement JSON](L6_SPLIT_VERDICT.json) · [CPU checks](L6_SPLIT_CPU.json) · [Stage-2B comparison](STAGE2B_VERDICT.json) · [Model](crystalspinor_l6_split.py) · [CPU test](test_l6_split_cpu.py) · [Guarded runner](run_l6_split_rtx3080.py)

Weights stayed in host memory between training and evaluation. No weights were written to disk.
