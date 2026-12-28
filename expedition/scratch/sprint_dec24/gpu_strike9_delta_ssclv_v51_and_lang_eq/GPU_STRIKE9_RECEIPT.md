# GPU_STRIKE9 receipt

All three strict gates failed. **SphereMap v5.1 is a no-go. Keep v4.** No upload, pull request or release change was made.

PID 2061897 had already exited on inspection. The ssclv-36 log ended at `post-exit 2 MiB` and the live board was at 2 MiB and 0% utilisation. The original sweep still required width 8 at both depths. I ran ssclv-28 and ssclv-38 and added the missing isolated BF16 timing control. I did not repeat training, calibration or the final quality evaluation.

The initial read-only board query ran directly after checking the PID. All three added benchmark stages and the final live query used the host guard, idle check, 12 GiB host minimum, offline mode and expandable segments. The guard deferred admission while another host job was active.

## 1. Delta-pass and skip-tail SSCLV

**Independence PASS.** With the next input fixed, zeroing 5,474,304 later history elements at depth two and 2,737,152 at depth three changed neither early states nor their caches. Both maximum absolute differences were 0.0. This is a measured intervention on one continuation per depth.

**Parity PASS. Speed and efficiency FAIL. Gate 1A FAIL.** All 13,824 emitted positions matched across six settings, two prompt sets and three repeats. All 108 final cache hashes matched. The standard fixed controls also matched the previous tokens and hashes in 54/54 cases. Each draft head occupied 14,723,072 bytes (14.04102 MiB).

Settings 24, 34, 26, 36, 28 and 38 all passed parity and failed both rate thresholds. The digits give depth d and block width W. The head proposes W minus one tokens and the last position can supply a bonus. Each row gives the minimum match count in a 384-token round and all nine final hashes. The rates are medians of three rounds, pooling 128 tokens per prompt over three prompts. Ratios are medians of paired ratios. The limits were 1.15× for both rates on both sets, with a 1.25× stretch target.

| d | W | Set | Tokens /384 | Caches /9 | Fixed tok/s | Fixed tok/J | SSCLV tok/s | SSCLV tok/J | Speed × | Efficiency × |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 4 | standard | 384 | 9 | 19.40968 | 0.24513 | 8.11690 | 0.10231 | 0.41801 | 0.41657 |
| 2 | 4 | fresh | 384 | 9 | 19.40088 | 0.24528 | 10.01244 | 0.12619 | 0.51608 | 0.51446 |
| 2 | 6 | standard | 384 | 9 | 19.45887 | 0.24500 | 5.71778 | 0.07182 | 0.29384 | 0.29314 |
| 2 | 6 | fresh | 384 | 9 | 19.46355 | 0.24511 | 7.16303 | 0.08999 | 0.36806 | 0.36738 |
| 2 | 8 | standard | 384 | 9 | 19.45935 | 0.24531 | 4.45690 | 0.05591 | 0.22889 | 0.22794 |
| 2 | 8 | fresh | 384 | 9 | 19.46474 | 0.24523 | 5.56023 | 0.06977 | 0.28555 | 0.28450 |
| 3 | 4 | standard | 384 | 9 | 19.47507 | 0.24543 | 7.32978 | 0.09219 | 0.37707 | 0.37564 |
| 3 | 4 | fresh | 384 | 9 | 19.46241 | 0.24522 | 10.02609 | 0.12606 | 0.51513 | 0.51362 |
| 3 | 6 | standard | 384 | 9 | 19.46578 | 0.24560 | 5.09682 | 0.06400 | 0.26213 | 0.26119 |
| 3 | 6 | fresh | 384 | 9 | 19.45215 | 0.24507 | 7.05108 | 0.08860 | 0.36248 | 0.36150 |
| 3 | 8 | standard | 384 | 9 | 19.49834 | 0.24569 | 3.94249 | 0.04951 | 0.20229 | 0.20146 |
| 3 | 8 | fresh | 384 | 9 | 19.48230 | 0.24513 | 5.47788 | 0.06874 | 0.28112 | 0.28030 |

Setting 24 gave the best paired ratios. On fresh prompts, 396 of 2187 proposals survived. At the measured block time, 3.4761 committed tokens per block would have reached the speed target. The decoder managed 1.5432. Full assumes every proposal succeeds and excludes the fixed remainder. That estimate depends on the measured timing.

| d | W | Set | Blocks | Accepted | % | Commit | Draft ms | Verify ms | Other ms | Need | Full tok/s | MiB/token | Kernels/token |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 4 | standard | 903 | 225 | 8.306 | 1.2492 | 102.275 | 52.010 | 1.301 | 3.473 | 25.709 | 9800.975 | 16803.956 |
| 2 | 4 | fresh | 729 | 396 | 18.107 | 1.5432 | 102.483 | 52.216 | 1.104 | 3.476 | 25.673 | 7947.289 | 13606.477 |
| 2 | 6 | standard | 885 | 222 | 5.017 | 1.2508 | 152.050 | 71.896 | 1.009 | 5.034 | 26.672 | 13337.255 | 24182.383 |
| 2 | 6 | fresh | 705 | 405 | 11.489 | 1.5745 | 152.069 | 71.913 | 1.005 | 5.036 | 26.668 | 10652.734 | 19296.607 |
| 2 | 8 | standard | 867 | 222 | 3.658 | 1.2561 | 201.502 | 91.813 | 1.026 | 6.587 | 27.179 | 16712.013 | 31235.753 |
| 2 | 8 | fresh | 693 | 396 | 8.163 | 1.5714 | 201.439 | 91.833 | 1.032 | 6.588 | 27.183 | 13415.875 | 25034.133 |
| 3 | 4 | standard | 891 | 237 | 8.866 | 1.2660 | 141.713 | 31.680 | 1.247 | 3.911 | 22.904 | 11884.488 | 17736.310 |
| 3 | 4 | fresh | 651 | 474 | 24.270 | 1.7281 | 141.730 | 31.698 | 1.063 | 3.905 | 22.924 | 8726.570 | 13009.117 |
| 3 | 6 | standard | 870 | 237 | 5.448 | 1.2724 | 211.174 | 44.745 | 1.011 | 5.752 | 23.353 | 16714.952 | 25666.094 |
| 3 | 6 | fresh | 627 | 483 | 15.407 | 1.7703 | 211.377 | 44.735 | 1.033 | 5.752 | 23.333 | 12090.061 | 18548.107 |
| 3 | 8 | standard | 852 | 237 | 3.974 | 1.2782 | 280.280 | 57.635 | 1.173 | 7.603 | 23.593 | 21363.949 | 33298.547 |
| 3 | 8 | fresh | 612 | 477 | 11.134 | 1.7794 | 279.875 | 57.479 | 1.040 | 7.582 | 23.641 | 15427.106 | 24012.922 |

The fixed graph had 6,118 kernel nodes and 5,525,097,568 logical weight bytes per token. Proposal runs W minus one times, then the last input, verification and commit each run once. The node counts exclude copies and host operations. Weight bytes count uses of the matrices, scales, embedding row and head. No hardware counter measured physical DRAM traffic.

| d | W | Propose | Last | Verify | Commit | Kernels | Propose B | Last B | Verify B | Block B |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | 4 | 3026 | 3019 | 9032 | 146 | 21275 | 2479666272 | 2464975968 | 3060121600 | 12964096384 |
| 2 | 6 | 3026 | 3019 | 12872 | 146 | 31167 | 2479666272 | 2464975968 | 3060121600 | 17923428928 |
| 2 | 8 | 3026 | 3019 | 16712 | 146 | 41059 | 2479666272 | 2464975968 | 3060121600 | 22882761472 |
| 3 | 4 | 4283 | 4276 | 5496 | 146 | 22767 | 3479430240 | 3464739936 | 2060357632 | 15963388288 |
| 3 | 6 | 4283 | 4276 | 7832 | 146 | 33669 | 3479430240 | 3464739936 | 2060357632 | 22922248768 |
| 3 | 8 | 4283 | 4276 | 10168 | 146 | 44571 | 3479430240 | 3464739936 | 2060357632 | 29881109248 |

### BF16 kernel

**Parity PASS.** The first BF16 kernel matched its own scalar calls but differed from the library on 5,645 outputs. Matching each shape's reduction order cut this to 0 of 37,306,368 across 77 projections and three widths. The maximum difference was 0 units in the last place (ULP). The new kernel also matched its own width-one calls. The comparisons cover widths 4, 6 and 8 in `chunk_gemv_bf16.cu`. The timing control also matched the native output bit for bit at each width.

| W | Serial ms | Chunk ms | Speed × |
| --- | --- | --- | --- |
| 4 | 2.017784 | 0.842495 | 2.395009 |
| 6 | 2.976106 | 1.326385 | 2.244677 |
| 8 | 3.965837 | 1.369170 | 2.891785 |

Times are milliseconds per traversal of 77 projections (138,412,032 weight bytes). Both graphs used the same inputs, 16 warmups and five paired rounds of 256 replays. The serial graph calls the original library once per vector. This measures the isolated projections, separate from acceptance and end-to-end decode.

## 2. SphereMap v5.1

**Gate 2 FAIL. No strict four-way dominance.** The selected uniform recipe used α = 0.75 with a 1% RMS floor and α = 0.375 in the output layers. Validation tested 32 grid points across uniform and surprise-weighted diagonal second moments plus two gentler output variants. The weighting is a diagonal approximation. No full Fisher matrix was fitted.

The earlier 4B run selected α = 0.25, despite the prompt's 0.75 reference. Its repeated raw PPL moved from 28.425148 to 28.824463. The hardest 21 v4 targets contributed -0.002325334 nats per token and the remaining 2,027 contributed +0.016275523. The [layer table](deliverable/RESULTS.md#single-layer-restorations) reports all 52 interventions.

Raw and fitted validation PPL fell from 18.910508 and 18.461141 to 18.524452 and 18.071296. The frozen recipe then ran once on 2,048 fresh tokens in eight windows at offset 180224. Six paired 64-token generation rounds used the same decoder as v4.

| Fit | KL | Top-1 % | Raw PPL | Fitted PPL | Temperature | tok/s | tok/J | Speed × | Efficiency × |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| v4 | 0.051950 | 87.988281 | 21.016333 | 20.269975 | 1.092005 | 19.601765 | 0.268010 | 1.000000 | 1.000000 |
| NF4 | 0.060461 | 85.595703 | 21.205797 | 20.341835 | 1.095653 | 24.722631 | 0.354999 | 1.260549 | 1.320701 |
| v5.1 | 0.048625 | 88.671875 | 21.100988 | 20.366473 | 1.094024 | 19.507708 | 0.267478 | 0.994866 | 0.993448 |

KL and Top-1 PASS against both. Raw PPL FAIL against v4 and PASS against NF4. Fitted PPL FAIL against both. The window wins in that order were [7, 5, 4, 3] against v4 and [8, 7, 5, 5] against NF4. Speed and efficiency FAIL at 99.486600% and 99.344806% of matched v4, versus 99.5% each. The margins around this cutoff are small.

Against the original loader the ratios were 0.9969107× and 0.9942445×. The matched comparison above determines the decision.

## 3. Causal WikiText-2 and batch-one dispatch

**Gate 3 FAIL.** All three seeds passed both 1.20× rate thresholds and beat fixed four-pass B on PPL. None beat dedicated two-pass A on PPL. A had lower test PPL and higher rates than every adaptive point. The [plot](deliverable/results/pareto.svg) shows all four thresholds.

Each arm trained for one epoch on 3,156,096 targets with 16,914,432 parameters and causal 128-token blocks. Full test PPL covers 376,576 predictions. The adaptive loss used weights 0.35 and 0.65 plus 0.1 times the squared last update. Validation selected C80 for each seed. The margin thresholds for C25, C50, C65 and C80 were 1.3125, 0.625, 0.375 and 0.1875.

The C++/CUDA dispatcher used two static graphs with a four-byte pinned flag. Fixed arms used a single graph. Each paired round scored 2,048 rolling histories, one query at a time with 128 preceding tokens. The five rounds include input and output copies, polling and any second graph. All speed and energy ratios use B.

| Seed | Policy | Test PPL | Rolling PPL | Test exit % | Live exit % | tok/s | tok/J | Speed × | Efficiency × |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 11 | A | 71.7517 | 58.5569 | 100.0000 | 100.0000 | 2367.1549 | 29.6946 | 1.90182 | 1.89742 |
| 11 | B | 85.2313 | 79.3867 | 0.0000 | 0.0000 | 1244.4298 | 15.6500 | 1.00000 | 1.00000 |
| 11 | C25 | 73.3872 | 61.9473 | 24.8064 | 28.9551 | 1331.6700 | 16.7084 | 1.06974 | 1.06864 |
| 11 | C50 | 73.8345 | 62.0944 | 50.0783 | 55.6641 | 1563.2909 | 19.5990 | 1.25521 | 1.25537 |
| 11 | C65 | 74.1378 | 62.1689 | 65.9219 | 70.1172 | 1724.5615 | 21.6145 | 1.38528 | 1.38014 |
| 11 | C80 | 74.4286 | 62.2842 | 81.8090 | 84.8633 | 1929.1512 | 24.1732 | 1.55023 | 1.54461 |
| 22 | A | 71.8259 | 58.3655 | 100.0000 | 100.0000 | 2363.2214 | 29.6352 | 1.89871 | 1.90540 |
| 22 | B | 87.9943 | 82.6787 | 0.0000 | 0.0000 | 1242.2489 | 15.5610 | 1.00000 | 1.00000 |
| 22 | C25 | 73.9454 | 60.6266 | 25.2602 | 29.5898 | 1335.7282 | 16.7825 | 1.07511 | 1.07423 |
| 22 | C50 | 74.3930 | 61.1867 | 50.3208 | 55.4688 | 1558.4279 | 19.5645 | 1.25384 | 1.25503 |
| 22 | C65 | 74.6894 | 61.5395 | 66.0501 | 70.2637 | 1724.0116 | 21.6165 | 1.38754 | 1.38664 |
| 22 | C80 | 74.9852 | 61.4205 | 81.8018 | 84.4727 | 1918.4144 | 24.0541 | 1.54431 | 1.54476 |
| 33 | A | 72.1549 | 57.0680 | 100.0000 | 100.0000 | 2362.2706 | 29.5710 | 1.90354 | 1.89991 |
| 33 | B | 86.0111 | 75.9718 | 0.0000 | 0.0000 | 1241.4415 | 15.5740 | 1.00000 | 1.00000 |
| 33 | C25 | 74.0260 | 60.0722 | 25.4432 | 30.3711 | 1341.3456 | 16.8169 | 1.07782 | 1.07875 |
| 33 | C50 | 74.5238 | 60.4895 | 49.9410 | 54.1992 | 1544.1188 | 19.3994 | 1.24333 | 1.24485 |
| 33 | C65 | 74.8266 | 60.5835 | 65.5429 | 70.1172 | 1718.5794 | 21.5518 | 1.38417 | 1.38383 |
| 33 | C80 | 75.1453 | 60.8192 | 81.5025 | 84.3262 | 1913.7434 | 24.0372 | 1.54135 | 1.54342 |

| Seed | Choice | Early | Switches | vs A | vs B | Flips | Compared | PPL vs A % | PPL vs B % |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 11 | C80 | 1738 | 540 | 539 | 696 | 134 | 1145 | 3.73089 | -12.67448 |
| 22 | C80 | 1730 | 527 | 468 | 723 | 161 | 1124 | 4.39848 | -14.78406 |
| 33 | C80 | 1727 | 535 | 480 | 740 | 135 | 1105 | 4.14443 | -12.63297 |

Early and Switches count early exits and changes of depth between successive queries. The A and B columns count different first predictions against each separately trained control. Flips counts changed predictions where C80 exited at two passes and C25 continued to four. Compared counts those queries. C has no recorded four-pass prediction where all policies exited early.

All 288 direct-versus-graph warmup checks passed. The five timed repetitions produced identical recorded decisions, predictions and losses. No repeat flips were observed.

## Board telemetry and teardown

Uncontrolled laptop. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

The 19 stages recorded 476,869 NVML readings within stage boundaries and 96.2326 Wh. Peak sampled memory was 4291.1875 MiB. The longest gap was 608.66 ms across stages and 18.87 ms inside timed windows. Every stage ended at zero allocated bytes and 2 MiB or less after exit.

The board was an RTX 3080 Laptop GPU (SM 86, 8 GiB). Peak board memory occurred in ssclv-28. Peak tensor allocation was 3426.118164 MiB. The 5.8 GiB limit passed. The longest polling gap occurred in quality-diagnostic. The CPU replay integrated the 100 Hz traces over 360 timed intervals and all stage intervals. Stage work units differ, so only paired time windows support the inference comparisons.

| Stage | Samples | Hz | Gap ms | Timed gap ms | Peak MiB | W | J/unit | Units/J | Wh | Live B | After MiB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| columns-aligned | 1152 | 99.999 | 50.966 | 0.000 | 555.188 | 20.800 | 0.003600 | 277.812020 | 0.066520 | 0 | 2 |
| columns-bf16 | 1247 | 100.000 | 59.208 | 0.000 | 555.188 | 20.102 | 0.003767 | 265.466738 | 0.069613 | 0 | 2 |
| columns-timing | 2528 | 100.000 | 61.265 | 12.032 | 729.188 | 56.607 | 0.031047 | 32.208903 | 0.397406 | 0 | 2 |
| decode-hybrid | 12021 | 100.000 | 70.063 | 11.693 | 3531.188 | 64.400 | 5.039833 | 0.198419 | 2.150329 | 0 | 2 |
| distill-heads | 5946 | 100.000 | 70.560 | 0.000 | 3479.188 | 70.958 | 0.005143 | 194.429846 | 1.171837 | 0 | 2 |
| independence-live | 926 | 102.629 | 386.401 | 0.000 | 3523.188 | 25.009 | 1.702843 | 0.587253 | 0.064330 | 0 | 2 |
| language-11 | 21289 | 100.000 | 66.615 | 10.159 | 1611.188 | 74.154 | 0.001394 | 717.244676 | 4.385127 | 0 | 2 |
| language-22 | 21151 | 100.000 | 54.025 | 10.161 | 1611.188 | 74.482 | 0.001391 | 718.737095 | 4.376021 | 0 | 2 |
| language-33 | 21306 | 100.000 | 52.900 | 16.998 | 1611.188 | 74.194 | 0.001396 | 716.292805 | 4.390954 | 0 | 2 |
| order-scalar | 52 | 99.999 | 73.516 | 0.000 | 593.188 | 13.438 | 0.024033 | 41.608677 | 0.001916 | 0 | 2 |
| quality-dev | 28027 | 100.000 | 54.799 | 0.000 | 3167.188 | 58.561 | 0.445216 | 2.246099 | 4.559015 | 0 | 2 |
| quality-diagnostic | 41357 | 100.057 | 608.656 | 0.000 | 3193.188 | 54.677 | 0.190367 | 5.253004 | 6.281274 | 0 | 2 |
| quality-final | 6630 | 100.000 | 70.935 | 0.000 | 3187.188 | 47.049 | 0.253845 | 3.939406 | 0.866459 | 0 | 2 |
| ssclv-24 | 41913 | 100.000 | 65.847 | 18.874 | 4055.250 | 74.803 | 6.803886 | 0.146975 | 8.708974 | 0 | 2 |
| ssclv-26 | 50404 | 100.000 | 67.585 | 15.843 | 4173.188 | 78.097 | 8.542497 | 0.117062 | 10.934396 | 0 | 2 |
| ssclv-28 | 61076 | 100.000 | 70.354 | 11.553 | 4291.188 | 78.082 | 10.349205 | 0.096626 | 13.246983 | 0 | 2 |
| ssclv-34 | 41845 | 100.000 | 69.439 | 12.025 | 4045.188 | 77.038 | 6.995694 | 0.142945 | 8.954488 | 0 | 2 |
| ssclv-36 | 53435 | 100.000 | 72.689 | 11.573 | 4153.188 | 77.792 | 9.020685 | 0.110856 | 11.546477 | 0 | 2 |
| ssclv-38 | 64564 | 100.000 | 68.425 | 17.666 | 4257.188 | 78.399 | 10.984737 | 0.091035 | 14.060463 | 0 | 2 |

Both public documents and all 19 stage metadata files carry the same uncontrolled-laptop board-only disclaimer. Public metadata uses a generic board label. The recorded numeric samples are unchanged. Live teardown returned 2 MiB and 0% GPU utilisation.

## Packaging and verification

**WEIGHTS=0 for this run and the deliverable.** I removed the run's temporary packed matrices and draft heads from its external cache. The three large language archives contained per-token losses and confidence margins. Their 56,764,815 compressed bytes were replaced by exact integer loss sums, counts and margin groups. The compact sums matched the original CPU arithmetic exactly. The largest PPL difference from the GPU reduction was 7.11e-14. All original language summary values and the SVG matched before removal.

**Repository-wide exception.** Other work in expedition already contains model weights, including `scratch/sprint_dec24/hermitian_weft_s1/cloud_out/candidate.pt`. I left unrelated checkpoints and test fixtures unchanged. A repository-wide zero-weight claim would be false.

The package contains 11,436,653 bytes (10.907 MiB). The Python source scan found no bare assertions, nested loop variable reuse or prohibited calls. All four CUDA units compiled for SM 86 under C++17 with optimisation and host warnings `-Wall -Wextra -Werror -Wconversion`. Device warnings were fatal. There are no separate C++ files, conditional graph nodes, build caches, binaries or logs in the package.

The strict prose gate with duplicate checking passed both public files (apros 0/0). The sorted manifest verified 112/112 entries. No logs appear in the manifest. The standard and silent checksum commands exited 0.

| CPU mode | Summary SHA-256 |
| --- | --- |
| `-I -B` | `e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9` |
| `-I -O -B` | `e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9` |
| `-I -B -W error` | `e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9` |

All modes ran with bytecode writes disabled. Report generation, verification and the replay script passed. The three modes produced byte-identical summaries, results pages and figures.

| Artifact | SHA-256 |
| --- | --- |
| `reproduce_cpu.sh` | `4b8a43ae94f8ff1813810de55e760a418d25e89c00cd8a7e141a8327bb1fc701` |
| Replay stdout | `e7014a00b542452438c3160f61729fbcfdc672e1200ed8dd6c9746793e3a7af9` |
| `RESULTS.md` | `2c36d6a121cb291240d83f2f40732b45d1cb8af067e79997e1131d177f226428` |
| `results/pareto.svg` | `5496661eb31cc174a52da7ee8ee4e1573b55082ecc1c2cb1ebe7c21c5572a64e` |
| `SHA256SUMS` | `9e3d7165e3e6a52cd54335a60970376b771d69efc3f582900ee64728f70aa363` |
