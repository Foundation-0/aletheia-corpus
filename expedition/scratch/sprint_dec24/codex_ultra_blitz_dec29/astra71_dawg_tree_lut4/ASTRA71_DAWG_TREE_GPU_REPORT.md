# ASTRA-71-GPU | Online DAWG trees on the RTX 3080 Laptop GPU

30 December 2026 · Dory-2.0-4B-SphereMap-v4-LUT4-Deconv · 4-bit LUT and 8-bit projections

**PARTIAL_DOMAIN_WIN. The locked cold-prose launch gate failed.** Optimized DAWG-8 was fastest overall at **41.66 tok/s**. It reached 1.180× Base, 1.101× PLD8 and 1.032× PLD4. It led on code and structured/math, trailed both linear arms on RAG, and increased cold-prose latency by **3.49%** against a 1% ceiling. Keep it off by default. The strongest case for further use is code, where it beat Base and PLD8 on all six prompts.

**Correctness** passed across both complete 24 × 6 runs. Each arm generated 7,059 IDs including any terminating EOS, for 84,708 IDs across the two runs. The 240 generations from the five other arms had **0/70,590** token differences against their paired Base, including lengths. All final cache digests matched. The independent replay also found identical sequences, proposals, selected paths and target predictions between the two runs. This establishes greedy token and final-state parity on this suite. It does not measure answer quality or establish equality of every logit.

[Raw run index](RUNS_GPU71.json) · [288 task measurements](receipts_gpu71/tasks.csv) · [60 family and overall rows](receipts_gpu71/headline.csv) · [Kernel timings](receipts_gpu71/microbench.csv) · [Full precision](receipts_gpu71/metrics.json)

## What changed

The [initial implementation](src/tree_runtime.py) already captured fixed-width CUDA graphs and reused decoded weights across K inputs in [tree_lut4_gemm.cu](src/tree_lut4_gemm.cu). PLD4 led the first pass at 40.33 tok/s overall. DAWG-8 took 4,235 steps against PLD8's 4,894, yet took 193.82 s against 186.16 s. The cost of verifying those steps erased the advantage.

The [optimized runtime](src/fast71.py) gathers the four convolution taps from each node's own path and batches the convolution, gates and pointwise normalization work. It keeps the shape of order-sensitive reductions, uses the release's one-token Triton recurrence on each parent state and writes results directly to the branch snapshots. One pinned copy stages the proposal. The CPU still reads predictions to decide the next branch. The packed CUDA kernel, graph widths, mask, search, commit policy and weights stayed fixed. Six full and padded GDP probes at K=8/12/16 compared output, convolution and recurrent tensors bytewise with zero differences.

**Why eight nodes worked best.** DAWG-8 improved from 36.42 to 41.66 tok/s overall and used 1.822 J/token in the follow-up, versus 2.184 for Base and 1.980 for PLD8. On code it reached 75.45 tok/s but forked on just two of 223 blocks. Long matches explain much of that result. On structured/math it forked 128 times and beat Base and PLD8 together on four of six prompts. Across the suite, extending K=12 to K=16 saved only four calls, left 32% of graph lanes unused and added 31.67 s of optimized decode time. DAWG-12's pooled margin over PLD8 was just 0.34%.

## Reading the two passes

Each family contains six prompts. Rates divide pooled counts by summed synchronized decode time. Both speedup columns use the same pass and family. **Hits/step** counts accepted draft advances per target call, including scalar bypasses in the denominator. It equals (emitted IDs − calls) / calls. Add one for emitted IDs per call. The release also credits matched terminal EOS for PLD in four PLD4 and five PLD8 code cases. The raw counters and the common definition are both retained.

**Res MiB** is peak PyTorch reserved memory. **Board MiB** is the largest in-window NVML reading, including CUDA context and any other board allocations. Per-task CSV also gives peak allocated memory. W is time-weighted board power. Wh covers only the timed windows. Every energy metric excludes CPU and system RAM.

## Optimized follow-up

| Family | Arm | tok/s | × Base | × PLD8 | Hits/step | Diff | Res MiB | Board MiB | W | J/tok | tok/J | Wh |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| code | Base | 35.39 | 1.000 | 0.567 | 0.000 | 0/1735 | 3134 | 3675 | 77.34 | 2.186 | 0.458 | 1.0534 |
| code | Linear_PLD4 | 59.33 | 1.677 | 0.950 | 2.149 | 0/1735 | 3332 | 3873 | 72.89 | 1.228 | 0.814 | 0.5921 |
| code | Linear_PLD8 | 62.44 | 1.765 | 1.000 | 3.943 | 0/1735 | 3548 | 4089 | 71.16 | 1.140 | 0.877 | 0.5493 |
| code | DAWG_8 | 75.45 | 2.132 | 1.208 | 4.290 | 0/1735 | 3484 | 4025 | 72.25 | 0.958 | 1.044 | 0.4615 |
| code | DAWG_12 | 65.12 | 1.840 | 1.043 | 4.670 | 0/1735 | 3682 | 4223 | 74.98 | 1.152 | 0.868 | 0.5550 |
| code | DAWG_16 | 49.63 | 1.403 | 0.795 | 4.689 | 0/1735 | 3842 | 4383 | 76.06 | 1.533 | 0.652 | 0.7386 |
| RAG | Base | 35.10 | 1.000 | 1.009 | 0.000 | 0/2286 | 3170 | 3711 | 76.91 | 2.191 | 0.456 | 1.3914 |
| RAG | Linear_PLD4 | 35.17 | 1.002 | 1.011 | 0.029 | 0/2286 | 3352 | 3893 | 76.37 | 2.172 | 0.460 | 1.3790 |
| RAG | Linear_PLD8 | 34.79 | 0.991 | 1.000 | 0.033 | 0/2286 | 3586 | 4127 | 76.52 | 2.199 | 0.455 | 1.3965 |
| RAG | DAWG_8 | 33.73 | 0.961 | 0.969 | 0.119 | 0/2286 | 3522 | 4063 | 77.21 | 2.289 | 0.437 | 1.4537 |
| RAG | DAWG_12 | 31.82 | 0.907 | 0.915 | 0.121 | 0/2286 | 3718 | 4259 | 78.05 | 2.453 | 0.408 | 1.5575 |
| RAG | DAWG_16 | 28.97 | 0.825 | 0.833 | 0.121 | 0/2286 | 3878 | 4419 | 77.76 | 2.684 | 0.373 | 1.7046 |
| structured/math | Base | 35.20 | 1.000 | 1.136 | 0.000 | 0/1859 | 3174 | 3715 | 77.54 | 2.203 | 0.454 | 1.1375 |
| structured/math | Linear_PLD4 | 39.09 | 1.111 | 1.262 | 0.534 | 0/1859 | 3352 | 3893 | 75.63 | 1.935 | 0.517 | 0.9991 |
| structured/math | Linear_PLD8 | 30.98 | 0.880 | 1.000 | 0.617 | 0/1859 | 3570 | 4111 | 75.47 | 2.436 | 0.411 | 1.2579 |
| structured/math | DAWG_8 | 41.76 | 1.187 | 1.348 | 1.656 | 0/1859 | 3524 | 4065 | 76.36 | 1.828 | 0.547 | 0.9442 |
| structured/math | DAWG_12 | 35.25 | 1.001 | 1.138 | 1.754 | 0/1859 | 3702 | 4243 | 76.62 | 2.174 | 0.460 | 1.1224 |
| structured/math | DAWG_16 | 27.35 | 0.777 | 0.883 | 1.770 | 0/1859 | 3882 | 4423 | 77.27 | 2.825 | 0.354 | 1.4587 |
| cold_prose | Base | 35.73 | 1.000 | 1.004 | 0.000 | 0/1179 | 3096 | 3637 | 76.31 | 2.136 | 0.468 | 0.6996 |
| cold_prose | Linear_PLD4 | 35.64 | 0.998 | 1.001 | 0.000 | 0/1179 | 3274 | 3815 | 74.17 | 2.081 | 0.481 | 0.6816 |
| cold_prose | Linear_PLD8 | 35.60 | 0.996 | 1.000 | 0.000 | 0/1179 | 3492 | 4033 | 73.79 | 2.073 | 0.482 | 0.6788 |
| cold_prose | DAWG_8 | 34.52 | 0.966 | 0.970 | 0.012 | 0/1179 | 3446 | 3987 | 75.27 | 2.180 | 0.459 | 0.7141 |
| cold_prose | DAWG_12 | 33.91 | 0.949 | 0.953 | 0.012 | 0/1179 | 3624 | 4165 | 75.87 | 2.238 | 0.447 | 0.7328 |
| cold_prose | DAWG_16 | 32.92 | 0.921 | 0.925 | 0.012 | 0/1179 | 3804 | 4345 | 76.05 | 2.310 | 0.433 | 0.7566 |
| overall | Base | 35.30 | 1.000 | 0.933 | 0.000 | 0/7059 | 3174 | 3715 | 77.08 | 2.184 | 0.458 | 4.2818 |
| overall | Linear_PLD4 | 40.36 | 1.143 | 1.067 | 0.367 | 0/7059 | 3352 | 3893 | 75.17 | 1.862 | 0.537 | 3.6517 |
| overall | Linear_PLD8 | 37.83 | 1.072 | 1.000 | 0.442 | 0/7059 | 3586 | 4127 | 74.90 | 1.980 | 0.505 | 3.8825 |
| overall | DAWG_8 | 41.66 | 1.180 | 1.101 | 0.667 | 0/7059 | 3524 | 4065 | 75.92 | 1.822 | 0.549 | 3.5734 |
| overall | DAWG_12 | 37.95 | 1.075 | 1.003 | 0.687 | 0/7059 | 3718 | 4259 | 76.80 | 2.023 | 0.494 | 3.9676 |
| overall | DAWG_16 | 32.43 | 0.919 | 0.857 | 0.688 | 0/7059 | 3882 | 4423 | 77.05 | 2.376 | 0.421 | 4.6586 |

## Initial measurement

| Family | Arm | tok/s | × Base | × PLD8 | Hits/step | Diff | Res MiB | Board MiB | W | J/tok | tok/J | Wh |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| code | Base | 35.41 | 1.000 | 0.566 | 0.000 | 0/1735 | 3134 | 3973 | 77.37 | 2.185 | 0.458 | 1.0532 |
| code | Linear_PLD4 | 59.22 | 1.673 | 0.947 | 2.149 | 0/1735 | 3332 | 4171 | 71.60 | 1.209 | 0.827 | 0.5827 |
| code | Linear_PLD8 | 62.50 | 1.765 | 1.000 | 3.943 | 0/1735 | 3548 | 4387 | 71.43 | 1.143 | 0.875 | 0.5508 |
| code | DAWG_8 | 58.54 | 1.653 | 0.937 | 4.290 | 0/1735 | 3484 | 4323 | 70.21 | 1.199 | 0.834 | 0.5780 |
| code | DAWG_12 | 48.32 | 1.365 | 0.773 | 4.670 | 0/1735 | 3680 | 4519 | 71.90 | 1.488 | 0.672 | 0.7172 |
| code | DAWG_16 | 36.51 | 1.031 | 0.584 | 4.689 | 0/1735 | 3840 | 4679 | 73.81 | 2.022 | 0.495 | 0.9743 |
| RAG | Base | 35.32 | 1.000 | 1.014 | 0.000 | 0/2286 | 3170 | 4009 | 77.46 | 2.193 | 0.456 | 1.3927 |
| RAG | Linear_PLD4 | 35.30 | 0.999 | 1.013 | 0.029 | 0/2286 | 3352 | 4191 | 76.26 | 2.161 | 0.463 | 1.3720 |
| RAG | Linear_PLD8 | 34.84 | 0.986 | 1.000 | 0.033 | 0/2286 | 3586 | 4425 | 76.16 | 2.186 | 0.457 | 1.3882 |
| RAG | DAWG_8 | 31.43 | 0.890 | 0.902 | 0.119 | 0/2286 | 3522 | 4361 | 76.24 | 2.426 | 0.412 | 1.5403 |
| RAG | DAWG_12 | 28.76 | 0.814 | 0.826 | 0.121 | 0/2286 | 3716 | 4555 | 76.30 | 2.653 | 0.377 | 1.6845 |
| RAG | DAWG_16 | 25.86 | 0.732 | 0.742 | 0.121 | 0/2286 | 3876 | 4715 | 76.61 | 2.962 | 0.338 | 1.8811 |
| structured/math | Base | 35.25 | 1.000 | 1.132 | 0.000 | 0/1859 | 3174 | 4013 | 77.40 | 2.196 | 0.455 | 1.1338 |
| structured/math | Linear_PLD4 | 39.25 | 1.113 | 1.260 | 0.534 | 0/1859 | 3352 | 4191 | 75.44 | 1.922 | 0.520 | 0.9927 |
| structured/math | Linear_PLD8 | 31.14 | 0.883 | 1.000 | 0.617 | 0/1859 | 3570 | 4409 | 75.20 | 2.415 | 0.414 | 1.2469 |
| structured/math | DAWG_8 | 32.95 | 0.935 | 1.058 | 1.656 | 0/1859 | 3524 | 4363 | 74.22 | 2.253 | 0.444 | 1.1632 |
| structured/math | DAWG_12 | 26.54 | 0.753 | 0.852 | 1.754 | 0/1859 | 3700 | 4539 | 75.50 | 2.844 | 0.352 | 1.4688 |
| structured/math | DAWG_16 | 20.39 | 0.578 | 0.655 | 1.770 | 0/1859 | 3880 | 4719 | 76.28 | 3.742 | 0.267 | 1.9322 |
| cold_prose | Base | 35.70 | 1.000 | 1.002 | 0.000 | 0/1179 | 3096 | 3935 | 75.35 | 2.111 | 0.474 | 0.6913 |
| cold_prose | Linear_PLD4 | 35.07 | 0.982 | 0.984 | 0.000 | 0/1179 | 3274 | 4113 | 73.72 | 2.102 | 0.476 | 0.6885 |
| cold_prose | Linear_PLD8 | 35.63 | 0.998 | 1.000 | 0.000 | 0/1179 | 3492 | 4331 | 72.54 | 2.036 | 0.491 | 0.6668 |
| cold_prose | DAWG_8 | 33.66 | 0.943 | 0.945 | 0.012 | 0/1179 | 3446 | 4285 | 72.81 | 2.163 | 0.462 | 0.7084 |
| cold_prose | DAWG_12 | 32.82 | 0.919 | 0.921 | 0.012 | 0/1179 | 3622 | 4461 | 73.08 | 2.227 | 0.449 | 0.7292 |
| cold_prose | DAWG_16 | 31.58 | 0.885 | 0.886 | 0.012 | 0/1179 | 3802 | 4641 | 73.44 | 2.326 | 0.430 | 0.7616 |
| overall | Base | 35.38 | 1.000 | 0.933 | 0.000 | 0/7059 | 3174 | 4013 | 77.07 | 2.178 | 0.459 | 4.2710 |
| overall | Linear_PLD4 | 40.33 | 1.140 | 1.063 | 0.367 | 0/7059 | 3352 | 4191 | 74.77 | 1.854 | 0.539 | 3.6358 |
| overall | Linear_PLD8 | 37.92 | 1.072 | 1.000 | 0.442 | 0/7059 | 3586 | 4425 | 74.50 | 1.965 | 0.509 | 3.8527 |
| overall | DAWG_8 | 36.42 | 1.029 | 0.961 | 0.667 | 0/7059 | 3524 | 4363 | 74.11 | 2.035 | 0.491 | 3.9899 |
| overall | DAWG_12 | 31.89 | 0.901 | 0.841 | 0.687 | 0/7059 | 3716 | 4555 | 74.81 | 2.346 | 0.426 | 4.5997 |
| overall | DAWG_16 | 26.69 | 0.754 | 0.704 | 0.688 | 0/7059 | 3880 | 4719 | 75.54 | 2.830 | 0.353 | 5.5492 |

## Cold-prose gate

The locked [preregistration](PREREGISTRATION_GPU71.json) requires each tree's sum of cold durations divided by the same pass's Base sum to be **strictly below 1.01**. It is stricter at equality than a ≤1% rule. Both complete runs exited with code 1 on this check after recording the summary and completing worker cleanup. PLD rows provide context only.

| Arm | Blocks | Steps | Initial s | vs Base | After s | vs Base | Gate before / after |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Base | 0 | 1179 | 33.0269 | +0.00% | 33.0015 | +0.00% | control |
| Linear_PLD4 | 2 | 1179 | 33.6221 | +1.80% | 33.0827 | +0.25% | control |
| Linear_PLD8 | 2 | 1179 | 33.0911 | +0.19% | 33.1178 | +0.35% | control |
| DAWG_8 | 25 | 1165 | 35.0240 | +6.05% | 34.1529 | +3.49% | fail / fail |
| DAWG_12 | 25 | 1165 | 35.9219 | +8.77% | 34.7682 | +5.35% | fail / fail |
| DAWG_16 | 25 | 1165 | 37.3348 | +13.04% | 35.8170 | +8.53% | fail / fail |

All tree widths verified 25 blocks for just 14 accepted draft advances across 1,179 live tokens. The [prep replay](ASTRA71_DAWG_TREE_PREP_REPORT.md) used 476 reference tokens with no cold tree hits or blocks. The generated continuations included more repeated suffixes. The optimized K=8 block intervals averaged 88.65 ms. Each block emitted an average of 1.56 IDs, worth about 44 ms at the measured Base rate. Even after the faster verification, that trade was unfavorable. No cold-specific fallback or task label entered the runtime.

## SOP-25 wall-clock results

Steps include scalar calls. Blocks count speculative calls and forks count blocks with siblings. Live lanes include the pending root and exclude padding. Block intervals run from the preceding host commit timestamp through the current speculative commit submission. They include staging and readback, and may include outstanding work from the previous commit. The first interval includes index construction. Full trial seconds also include the final stream drain. The rate change compares the same arm across the two passes.

| Family | Arm | Steps | Blocks | Forks | Live lanes | Initial block ms | After block ms | Initial s | After s | Δ tok/s |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| code | DAWG_8 | 328 | 223 | 2 | 100.0% | 119.90 | 89.92 | 29.638 | 22.996 | +28.89% |
| code | DAWG_12 | 306 | 201 | 3 | 75.4% | 164.14 | 117.78 | 35.910 | 26.644 | +34.78% |
| code | DAWG_16 | 305 | 200 | 3 | 56.8% | 222.91 | 159.90 | 47.520 | 34.959 | +35.93% |
| RAG | DAWG_8 | 2042 | 163 | 35 | 100.0% | 122.07 | 90.13 | 72.735 | 67.776 | +7.32% |
| RAG | DAWG_12 | 2039 | 159 | 37 | 80.8% | 165.17 | 115.77 | 79.474 | 71.834 | +10.64% |
| RAG | DAWG_16 | 2040 | 158 | 37 | 65.6% | 222.86 | 157.99 | 88.399 | 78.915 | +12.02% |
| structured/math | DAWG_8 | 700 | 398 | 128 | 100.0% | 120.94 | 90.52 | 56.419 | 44.511 | +26.75% |
| structured/math | DAWG_12 | 675 | 373 | 176 | 86.7% | 165.28 | 118.14 | 70.036 | 52.739 | +32.80% |
| structured/math | DAWG_16 | 671 | 369 | 175 | 75.2% | 224.23 | 160.59 | 91.191 | 67.967 | +34.17% |
| cold_prose | DAWG_8 | 1165 | 25 | 6 | 100.0% | 121.34 | 88.65 | 35.024 | 34.153 | +2.55% |
| cold_prose | DAWG_12 | 1165 | 25 | 6 | 81.0% | 163.33 | 113.01 | 35.922 | 34.768 | +3.32% |
| cold_prose | DAWG_16 | 1165 | 25 | 6 | 66.8% | 220.67 | 153.63 | 37.335 | 35.817 | +4.24% |
| overall | DAWG_8 | 4235 | 809 | 171 | 100.0% | 120.89 | 90.22 | 193.817 | 169.436 | +14.39% |
| overall | DAWG_12 | 4185 | 758 | 222 | 82.2% | 164.89 | 117.38 | 221.341 | 185.985 | +19.01% |
| overall | DAWG_16 | 4181 | 752 | 221 | 68.0% | 223.47 | 159.63 | 264.445 | 217.658 | +21.50% |

### One branched step, measured separately

[Profiling code](src/profile71.py) replayed the fourth target call of `percentile-inserts` at cache position 398, after three generated IDs. K=8/12/16 used 8/12/14 live nodes and emitted the same four IDs. Each sample started from the same restored prefix. No diagnostic timing enters the headline tables.

**Wall and GPU timing in ms.** The first four timing columns describe seven replays per cell without internal markers. Residual = wall − GPU verify − GPU commit. This includes Python, transfers, scheduling and event overhead. Draft through Drain partition the same wall interval on the CPU clock. Readback includes waiting for the graph, so adding it to GPU time would double count. Capture is the separate one-time wall cost inside both capture contexts, including graph setup and instantiation. Warm-up and first replay are outside this column.

| Pass | K | Wall | GPU verify | GPU commit | Residual | Draft | Stage | Launch | Readback | Walk + enqueue | Drain | Capture |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial | 8 | 117.885 | 116.686 | 0.995 | 0.204 | 0.033 | 0.085 | 0.605 | 116.114 | 0.078 | 0.969 | 483.818 |
| Initial | 12 | 162.317 | 161.051 | 1.033 | 0.233 | 0.039 | 0.097 | 0.877 | 160.210 | 0.091 | 1.003 | 633.038 |
| Initial | 16 | 221.955 | 220.629 | 1.052 | 0.275 | 0.043 | 0.110 | 1.225 | 219.447 | 0.114 | 1.016 | 823.670 |
| After | 8 | 88.223 | 87.008 | 1.053 | 0.161 | 0.032 | 0.047 | 0.343 | 86.698 | 0.074 | 1.029 | 161.181 |
| After | 12 | 115.348 | 114.080 | 1.108 | 0.160 | 0.037 | 0.051 | 0.494 | 113.617 | 0.063 | 1.086 | 196.350 |
| After | 16 | 158.186 | 156.871 | 1.127 | 0.188 | 0.042 | 0.063 | 0.669 | 156.236 | 0.077 | 1.101 | 192.428 |

**Device phases in ms.** Each value averages three additional replays with external CUDA events inside both graphs. LUT4 includes the rotation and tiled projection. W8 covers 8-bit projections and the head from the same CUDA file. GDP excludes the packed projections. Mask covers causal comparison, KV covers per-node and commit path writes, and SDPA includes preparing each query and running scaled dot-product attention. Restore covers non-KV commit work. Other includes norms, adapters, elementwise operations and logit selection. Wall includes instrumentation and host work. The markers perturb latency, so use the preceding table for block speedup.

| Pass | K | LUT4 | W8 | GDP | Mask | KV | SDPA | Attn rest | Restore | Other | Wall |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial | 8 | 43.105 | 6.825 | 38.648 | 0.883 | 3.585 | 10.739 | 0.399 | 0.664 | 17.048 | 122.141 |
| Initial | 12 | 47.325 | 11.263 | 59.408 | 1.342 | 5.683 | 16.477 | 0.400 | 0.677 | 24.284 | 167.125 |
| Initial | 16 | 68.304 | 15.487 | 79.429 | 1.804 | 7.473 | 22.010 | 0.415 | 0.680 | 30.766 | 226.678 |
| After | 8 | 45.014 | 7.127 | 11.604 | 0.886 | 3.835 | 11.452 | 0.419 | 0.685 | 10.790 | 91.986 |
| After | 12 | 50.677 | 12.038 | 15.894 | 1.397 | 6.233 | 18.070 | 0.428 | 0.707 | 14.392 | 120.036 |
| After | 16 | 73.252 | 16.373 | 20.079 | 1.816 | 8.145 | 24.093 | 0.427 | 0.711 | 16.948 | 162.105 |

On the matched step, uninstrumented K=8/12/16 wall time dropped by **25.2%, 28.9% and 28.7%**. At K=16 the GDP interval fell from 79.43 to 20.08 ms. The LUT4 interval rose from 68.30 to 73.25 ms. This is a runtime speedup with no evidence of a faster LUT4 kernel. Host residual was under 0.3 ms throughout.

### Projection microbenchmark

Five timed graph batches per shape and width, median divided by calls per batch. Smaller shapes used 16 calls per batch and the 131,072-row head used two. Speedup compares K separate v4 scalar calls with one K-wide call. These are repeated projections with reused inputs, so cache behavior may differ from a model pass. [All 18 format and shape pairs](receipts_gpu71/microbench.csv) have timings at widths 1, 8, 12 and 16.

| Format | Input → output | K | v4 scalar µs | K-wide µs | × vs K scalar |
| --- | --- | ---: | ---: | ---: | ---: |
| LUT4 | 3072 → 3072 | 8 | 17.54 | 52.61 | 2.67 |
| LUT4 | 3072 → 3072 | 12 | 17.54 | 64.64 | 3.26 |
| LUT4 | 3072 → 3072 | 16 | 17.54 | 95.36 | 2.94 |
| LUT4 | 3072 → 12288 | 8 | 65.92 | 215.81 | 2.44 |
| LUT4 | 3072 → 12288 | 12 | 65.92 | 315.26 | 2.51 |
| LUT4 | 3072 → 12288 | 16 | 65.92 | 460.42 | 2.29 |
| W8 | 3072 → 131072 | 8 | 1124.35 | 4654.59 | 1.93 |
| W8 | 3072 → 131072 | 12 | 1124.35 | 5977.09 | 2.26 |
| W8 | 3072 → 131072 | 16 | 1124.35 | 8615.94 | 2.09 |

All 108 format, shape and width comparisons at K=1/2/4/8/12/16 passed in each full run. The diagnostic repeated the full v4 scalar comparison over 15,829,504 output bytes and independently evaluated four rows per shape in PyTorch over 6,192 bytes. Both byte differences were zero. The PyTorch check follows the prescribed pairwise traversal, rounds after each multiply-add and reproduces the warp reduction order. It covers sampled rows, while the packed v4 comparison covers all output rows for each sampled matrix.

## Experimental scope

- Hardware was GPU 0, NVIDIA GeForce RTX 3080 Laptop GPU, 8 GiB, sm_86. The uncontrolled laptop reported an 80 W cap. One paired rotation per prompt per pass gives point estimates. Small margins can reflect power, thermals, host contention and position in the rotation.
- The [sealed harness](src/run_gpu_bench71.py) and [plan](PREREGISTRATION_GPU71.json) remain byte-identical to prep. The plan names Base, PLD8 and DAWG-8/12/16. The [launcher](src/live71.py) invokes the validated `--gpu` entry, supplies the specified guard options at its exec boundary, records per-step data and appends the requested PLD4 after the five rotated arms on each prompt. PLD4 uses the shipped lookup, verifier and width-four kernel. Its fixed last position is a possible order effect. The [follow-up](src/post71.py) repeats all six arms as a separate experiment.
- Every generation uses the same prompt snapshot within its block, batch one, four loops, greedy first maximum, EOS 2 or 11 and a 512-ID cap. Only the prompt and template enter prefill. Trees use the prompt and emitted history, minimum suffix three, depth eight and at most three children. PLD uses the prompt alone. The comparison changes indexing as well as branching.
- Synchronized wall time includes index construction, lookup, proposal staging, target verification, acceptance, commits, updates and per-step logging. It excludes prefill, capture, warm-up, telemetry startup, hashing and teardown. At the end of each arm the release hashes the concatenated bytes of all 56 convolution, 56 recurrent, 15 K and 15 V tensors in fixed order. The offline verifier compares those digests. Raw cache tensors were not retained.
- The sampler targeted 5 ms. The independent verifier clips and interpolates both endpoints of each trapezoid, sums joules and divides by time or tokens as appropriate. There were 248,064 initial and 226,907 follow-up in-window samples. The lowest per-run cadence was 199.995 Hz after rounding, and the largest gap was 25.34 ms, within the 160 Hz and 200 ms gates. The six arms together used 25.8984 Wh initially and 24.0157 Wh in the follow-up. The nominal poll rate does not imply that the board sensor refreshes every 5 ms.
- The guard admitted both full runs with more than 10 GiB available. Available RAM later dipped below 1 GiB during part of the optimized RAG and first structured prompt. The [partial host trace](gpu_runs/post_partial_host.txt) began after pressure became apparent and uses ten-second samples. No affected observations were removed. Pooled Base throughput changed from 35.38 to 35.30 tok/s and PLD8 from 37.92 to 37.83. Similar controls cannot rule out local interference.
- Two earlier setup attempts stopped before a complete six-arm block. An [instrumentation binding error](gpu_runs/initial-1798677178.log) preceded model loading. A [width mismatch](gpu_runs/initial-1798677186.log) in the supplemental PLD4 logging wrapper stopped the second attempt. The corrected launcher passes the width to both capture and the logged generator. All scored work restarted at prompt one. The run index selects only the complete trials and diagnostics.

## Verification and cleanup

- [Independent verifier](verify_gpu71.py) and [results](receipts_gpu71/verification.json) reconstructed the prompt IDs, proposals, parent choices and walk from the observed prefix using a separate suffix scan. The verifier checked 59,436 per-step records, termination, rotations, final cache digests, telemetry and cross-pass predictions. The CSV and Markdown headline values are checked against the recomputed metrics. The benchmark's summaries are cross-checks only.
- [Mutation suite](mutate_gpu71.py) and [rejection log](receipts_gpu71/mutations.json) show **147/147 killed**. These include 15 executable integration and pooling formula changes tested against analytic controls. The rest alter copies of evidence, trace fields, cleanup, calibration, profiling or manifest entries. Only explicit rejections or wrong numeric answers count. The separate [prep suite](receipts_gpu71/prep_mutations.json) killed 134/134 algorithm mutations.
- [Three-mode receipts](R4_PARITY_GPU71.json) cover both verifiers and both mutation programs under `-I -B`, `-I -O -B` and `-I -B -W error`. All 12 checks returned 0 with empty stderr and identical stdout hashes per program. The AST scan found zero bare assertions across 19 Python files. The prep verifier reports the expanded file count, so its output hash differs from the original prep receipt.
- [GPU_TEARDOWN_71.json](GPU_TEARDOWN_71.json) and [post-run nvidia-smi](receipts_gpu71/nvidia_after.txt) show 2 MiB before and after each complete run and diagnostic, no remaining compute PID, and zero PyTorch allocated and reserved bytes. Each GPU worker ran inside `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3000` with `CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`. The sealed worker maps GPU 0 to its UUID internally.
- The loader checked `Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/model.safetensors` before inference. The post-run SHA-256 still matched `56d8fee78a570a02758e66d3978837b986f4b8322e0fc94b54b28ec5b1fb0ef1`. The release was read-only. The v4 layout permutation was confined to in-memory tensors. The [GPU manifest](SHA256SUMS_GPU71.txt) covers the report, sources, corpus, receipts, benchmark logs and raw measurements. It excludes itself, transient caches and the two live session transcripts.

### Reproduction

Use the same offline environment and release. Each GPU command below independently acquires the guard. The two full runs can return nonzero on the cold gate. Inspect the log and summary before proceeding. Set `INITIAL71` to the fresh initial run directory printed by the launcher for new diagnostic runs.

```bash
bash launch71.sh initial
export INITIAL71=gpu_runs/1798677251285852707
bash launch71.sh profile
bash launch71.sh profile_opt
bash launch71.sh optimized
```

The following checks use the archived runs and need no GPU. Run these before adding any fresh logs to the evidence tree. For a new experiment update [RUNS_GPU71.json](RUNS_GPU71.json) to point to its own raw records and use [collect_gpu71.py](collect_gpu71.py) to derive the tables.

```bash
P="$HOME/.venvs/aletheia-gpu/bin/python"
sha256sum -c SHA256SUMS_GPU71.txt
"$P" -I -B verify_gpu71.py
"$P" -I -B mutate_gpu71.py
"$P" -I -B run_r4_gpu71.py --check
```
