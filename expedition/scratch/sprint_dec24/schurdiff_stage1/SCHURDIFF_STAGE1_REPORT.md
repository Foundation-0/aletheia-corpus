# LPI-328a | SchurDiff-0.5B-Coder on the local RTX 3080

**STAGE1_FAIL. No Stage 2. Cloud spend $0.** Eight rounds saved 20.73% of synchronized generation wall time against ten, but recovered 21 fewer IDs. The learned Gram beat shuffled features by only 6 of 16,640 IDs. The spacing advantage came entirely from one family of Python modules. A second fit with all detected target-in-prefix overlaps removed missed the same quality gates.

This is a masked ID restoration experiment on local CPython sources, run 2026-12-24. The name is a proposed destination. No weights were published and no generated code ran. Restoration cannot establish functional pass@1.

## Locked decision

The [master synthesis](../LPI328_MASTER_SYNTHESIS_ASTRA.md) specifies full deep recomputation for Run 1. I used it for the primary decision and measured L0 and approximate deep reuse separately. See the [pre-run choices](PROTOCOL.md) and [frozen hashes](freeze.sha256). The cache probe found an implementation error. Its separately timed correction is an engineering diagnostic and cannot change the verdict.

| Gate | Required | Frozen run | Result |
|---|---:|---:|---|
| vs PACT 8 | ≥ +2.0 pp | +1.2981 pp | Fail |
| vs shuffled Gram 8 | ≥ +2.0 pp | +0.0361 pp | Fail |
| vs confidence 8 | ≥ +2.0 pp | −0.2464 pp | Fail |
| vs confidence 10 | ≥ 0 pp | −0.1262 pp | Fail |
| Time saved vs confidence 10 | ≥ 15% | 20.7302% | Pass |
| Selector share | ≤ 10% | 0.8325% | Pass |
| Both primary Holm p | each < 0.01 | 1 and 1 | Fail |
| Strict separation | zero complete target spans in fit inputs | 2 distinct in 3 fit prefixes, 0 in sensitivity fit | Fail for literal split |
| L0 QKV and logit drift | 0.0 | 0.015625 and 1.1875 initially | Fail for initial path |

Each file contributes 65 IDs. Two percentage points require at least 333 extra correct IDs. The three differences were +216, +6 and −41. One miss is sufficient for a kill.

## Paired results from the original run

| Arm | Correct IDs | Accuracy % | Wall s | Median B=4 ms | Selection ms total |
|---|---:|---:|---:|---:|---:|
| Schur 8 | 1377 | 8.2752 | 20.6805 | 323.26 | 172.17 |
| PACT 8 | 1161 | 6.9772 | 21.1313 | 323.03 | 134.93 |
| Shuffled Gram 8 | 1371 | 8.2392 | 20.7374 | 323.60 | 184.48 |
| Confidence 8 | 1418 | 8.5216 | 21.8929 | 321.86 | 25.91 |
| Confidence 10 | 1398 | 8.4014 | 26.0887 | 400.84 | 32.51 |
| Initial L0 cache | 1406 | 8.4495 | 21.0870 | 322.41 | 172.03 |
| Initial L0 plus deep refresh | 1327 | 7.9748 | 21.5130 | 329.31 | 170.92 |
| Clean Schur 8 | 1387 | 8.3353 | 21.1356 | 323.52 | 172.28 |
| Clean shuffled Gram 8 | 1370 | 8.2332 | 20.6981 | 323.44 | 184.36 |

No arm restored a whole 65-ID target. Timing sums include the common token selection, scheduling, commits, CUDA synchronization and any thermal waits inside generation. Prefixes were device resident. Scoring, host copies of predictions, fit and load are outside generation wall and inside the process budget. CUDA events bracket the arm-specific work after greedy top token and log probability through updating IDs and open sites. They measure stream time. The small differences among eight-round medians give no evidence that the learned selector itself accelerated inference.

| Schur vs | Wins | Losses | Ties | One-sided p | Holm p |
|---|---:|---:|---:|---:|---:|
| PACT | 106 | 102 | 48 | 0.417641 | 1 |
| Shuffle | 79 | 88 | 89 | 0.780436 | 1 |
| Confidence 8 | 71 | 89 | 96 | 0.933589 | descriptive |
| Confidence 10 | 82 | 91 | 83 | 0.776411 | descriptive |
| Clean vs PACT | 107 | 98 | 51 | 0.288222 | 1, sensitivity |
| Clean vs clean shuffle | 88 | 79 | 89 | 0.268003 | 1, sensitivity |
| Clean vs confidence 8 | 76 | 87 | 93 | 0.826353 | descriptive |
| Clean vs confidence 10 | 84 | 89 | 83 | 0.675803 | descriptive |

For each comparison let w and l count files with strictly more and fewer correct IDs. With n=w+l the exact tail is Σ from j=w to n of binom(n,j)/2ⁿ, including 1 when n=0. Sort the two primary p-values and four unrun B/C values of 1. At rank i starting at 1 use the running maximum of (7−i)pᵢ capped at 1. The confidence comparisons are engineering vetoes in the synthesis. Even without multiplicity correction neither confidence comparison supports superiority. The clean sensitivity family is shown separately and supplies no second opportunity to pass. Exact fractions and paired scores in inventory order are in [the replay](replay_schurdiff_s1.json).

## SOP-27 | Why did accuracy fail?

**Gram alignment.** Shuffling open feature rows while leaving logits fixed changed 11,397 final predictions. Only 24/256 first-round site sets stayed identical. Despite this large intervention, the fitted rule lost to the shuffled control on more files than it won. Its small positive mean was insufficient. Pure confidence recovered the most IDs of all primary schedules. Faster selection alone cannot close a quality gap.

**Module concentration.** These descriptive groups were calculated after scoring. Counts are correct IDs, with no subgroup tests or retuning.

| Module family | Files | Schur | PACT | Shuffle | Conf 8 | Conf 10 |
|---|---:|---:|---:|---:|---:|---:|
| encodings | 43 | 671 | 436 | 634 | 648 | 636 |
| idlelib | 28 | 86 | 76 | 88 | 91 | 100 |
| asyncio | 21 | 52 | 68 | 54 | 67 | 56 |
| lib2to3 | 20 | 40 | 50 | 63 | 55 | 40 |
| Top-level files | 66 | 240 | 225 | 252 | 269 | 272 |
| Other packages | 78 | 288 | 306 | 280 | 288 | 294 |

The 43 encoding modules provided +235 IDs against PACT. The other 213 files gave −19. Against shuffle the corresponding counts were +37 and −31. Files from related modules share templates. The exact tail assumes independent non-tied files with equal win odds under the null, conditional on the fitted model. Clustering limits that interpretation. Base-model memorization cannot be excluded.

## Data and fit audit

The local [inventory](inventory.json) stores relative paths, raw hashes, lengths, prefixes and targets. [inventory.py](inventory.py) reads UTF-8 Python files under the specified CPython 3.12.16 root, omits site-packages, test, tests and idle_test components, tokenizes without specials, then takes 128 preceding IDs and 65 target IDs at floor(length/2). SHA256 of relative path orders the 592 eligible files. Keeping the first copy per target leaves 585. Indices are zero-based. Fit [0,256), dev [256,320), test [320,576). All arms share the exact 256 test files. No target answers entered the model or flip loss as labels. Target values were used for duplicate screening and scoring. All generation finished before the primary scoring pass.

**The prescribed split cannot certify zero token overlap.** No fit/test path, full prefix or target duplicate was found across the corresponding fields. A cross-field scan detected full test targets 358 and 387 inside fit prefixes 78 and 213, and target 358 inside prefix 157. These are encoding-table fragments. I retained the literal fit only to audit the specification. For a separately initialized fit I replaced indices 78, 157 and 213 with 576, 577 and 578 in order. No 65-ID test target occurs in those 256 fit prefixes. The clean head was fitted first from its own rows, without using the refresh basis. Dev probes avoided 269, 290 and 293 for the same reason. The check does not rule out shorter shared fragments. Clean Schur gained 1.3582 pp over PACT and 0.1022 pp over clean shuffle, trailed eight-round confidence by 0.1863 pp and trailed ten by 0.0661 pp. Its 18.99% time saving also failed to offset the quality loss.

Local fredzzp/open-dcoder-0.5B revision `d0d86d5b99960c05258bb1f8265dd91564dbac67` was loaded directly from safetensors. Weight SHA256 `59c1a005f4b672bdd3bbdab6258b283dff3b87bab5cc4bbc0d479e8388f77b6e`. Tokenizer SHA256 `4f3ead5ffbb2abfb9e51757b104af5174f59c994ff3b2ca715d344dc66ee1f4e`. The [GPU port](gpu.py) checks tied weights and implements 24 frozen BF16 layers with noncausal SDPA, RMSNorm, RoPE, grouped keys and values and the shifted head at i−1. No remote code or downloads. All 65 slots start at 151643 and are filled even after EOS.

Seed 328 fixes initialization, permutations and controls. At fit time each initial canvas produces four single-site greedy commits at confidence ranks 1, 22, 44 and 65. Each labels flips at the other 64 sites. The shared symmetric predictor pools directed observations. A bias-free 896→64 projection of normalized pre-head states gives unit rows U and C=UUᵀ. Fit sigmoid(b+softplus(a)Cᵢⱼ²) by BCE, 200 AdamW steps of 32 canvases, betas 0.9/0.95, decay 0.1, norm clip 1, ten-step linear warm-up to 0.003 then cosine to 0.0003. Initial a=0, b=−1. The literal fit had 15,448 flips of 65,536, ending at a=0.164924, b=−1.265379. Clean had 15,399, ending at a=0.162670, b=−1.265494. [Development evidence](development.json) includes all step losses. No claim of held-out probability calibration.

Every forward rebuilds the open-site Gram. With r rounds left commit ceil(open/r) sites, selecting the leftmost maximum of log pᵢ + 0.5 log(0.1+Cᵢᵢ). After pivot k subtract C[:,k]C[k,:]/(0.1+Cₖₖ) and exclude k. The PACT port uses the specified fixed quota in place of the original probability-product stopping rule. The largest feasible gap capped at eight cannot increase as the selected set grows, so greedy selection at this gap implements stable gap relaxation from 8 through 1. Confidence uses leftmost ties. Each B=4 group has randomized arm order.

## SOP-27 | Where did cache drift originate?

**L0.** In the first implementation the initial forward projected 4×193 rows. Later forwards projected changed rows in smaller BF16 GEMMs and scattered them into cached pre-RoPE QKV. Across 104 development batch-round comparisons, maximum absolute differences were 0.015625 in QKV, 2.625 in final pre-head states and 1.1875 in logits. The first-round site sets matched on all 256 files, but 2,464 output IDs ultimately differed. Reuse is algebraically valid for unchanged rows. Changing the projection shape for new rows failed the required numerical identity.

**Isolated repair.** After the locked run and cooldown, [the follow-up](repair/gpu.py) used the same weights and saved head. It precomputed a token-indexed BF16 L0 QKV table in the original 4×193 shape with padding on the last chunk. Changed rows use table lookups, unchanged rows reuse QKV, and RoPE is applied at the actual position. The first round still uses dense projection. There was no further training, schedule search or primary test. All 64 groups were replayed in a second guarded process to compare engineering variants. The dense reference reproduced every original Schur commit and predicted ID. Separate untimed checks compared each cached forward with a fresh dense forward on the same canvas.

| Follow-up, B=4 | Correct IDs | Wall s | Median ms | Effect |
|---|---:|---:|---:|---|
| Dense Schur | 1377 | 20.64025 | 322.874 | Reference |
| Repaired L0 | 1377 | 20.58270 | 322.143 | 0.279% less wall before table setup |
| Repaired L0 + K-frozen rank-8 ΔV | 1316 | 20.98381 | 328.437 | 1.949% more wall than L0 alone |

**Exact L0 achieved in the repair.** Maximum QKV, pre-head and open-logit drift were each **0.0** over all 512 held-out batch-round comparisons. All cached picks and predictions matched. L0 saved a median 0.871 ms per paired group and won 51/64 groups. The table cost 333.844 MiB and 0.22430 s to build. Counting setup makes this workload 0.808% slower than dense Schur. The 20.73% primary saving came from the eight-round schedule. No cache was used in that comparison.

**Deep refresh.** For each L1 through L23 the fit-only rank-1-confidence pivot probes furnished a covariance of unchanged-row ΔV. Take its top eight right eigenvectors B, then store BF16 B and BᵀWᵥ. On each forward recompute Q, keep previous K on unchanged rows and add B times the change in eight projected coefficients to cached V. Recompute changed K,V rows directly. No current full ΔV or SVD is needed in the generation branch. The subsequent layers, attention and MLPs still run. Replacing one fused QKV multiply with more projections, copies and indexed writes offered no measured saving. Refresh was slower than exact L0 in **64/64** paired groups. It changed 11,105 final predictions and lost 61 correct IDs (−0.3666 pp) relative to exact L0.

### Single-layer obstruction

On development files 256 through 259 the dense selector committed nine sites per file. The next forward had 224 open predictions. Each intervention below starts from the original pre-commit cache and changes one layer. Relative movement is the pooled Frobenius norm ratio on unchanged rows. E8 is the fraction of squared change in the best rank-eight approximation per file, pooling energies. The actual online basis is fixed from fit, so E8 is an oracle diagnostic. KL is mean KL(dense ‖ intervention) over open sites in nats. K and V columns isolate frozen K and rank-8 V respectively, with the other projection recomputed. These branches also change GEMM shapes, so small differences can include BF16 rounding. The joint column includes both changes. Flips count greedy token mismatches.

| Layer | ΔK % | ΔV % | K E8 % | V E8 % | K KL | V KL | Joint KL | Joint flips |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | n/a | n/a | n/a | n/a | 0 (repair) | 0 |
| 1 | 0.24 | 5.18 | 71.05 | 64.10 | 0.000880 | 0.004391 | 0.003467 | 13 |
| 2 | 0.39 | 5.50 | 65.71 | 68.00 | 0.002060 | 0.011511 | 0.014919 | 13 |
| 3 | 2.05 | 7.85 | 78.14 | 75.61 | 0.004409 | 0.017469 | 0.021304 | 26 |
| 4 | 2.93 | 11.37 | 80.44 | 72.40 | 0.018079 | 0.005534 | 0.004910 | 18 |
| 5 | 7.15 | 14.63 | 86.71 | 80.59 | 0.004053 | 0.003340 | 0.002886 | 17 |
| 6 | 5.68 | 19.06 | 86.16 | 81.07 | 0.004588 | 0.008812 | 0.008535 | 24 |
| 7 | 11.12 | 18.30 | 85.56 | 81.56 | 0.002574 | 0.006331 | 0.005839 | 19 |
| 8 | 0.67 | 20.13 | 83.60 | 75.86 | 0.007328 | 0.007544 | 0.016071 | 23 |
| 9 | 14.98 | 25.38 | 83.75 | 77.85 | 0.036595 | 0.067348 | 0.082218 | 35 |
| 10 | 13.81 | 28.31 | 84.42 | 74.73 | 0.006312 | 0.038510 | 0.011722 | 29 |
| 11 | 21.70 | 29.30 | 81.25 | 78.62 | 0.004254 | 0.013511 | 0.014706 | 27 |
| 12 | 13.97 | 35.14 | 81.27 | 72.51 | 0.009474 | 0.068310 | 0.061458 | 35 |
| 13 | 19.66 | 30.20 | 77.72 | 71.23 | 0.006246 | 0.014378 | 0.021475 | 29 |
| 14 | 15.28 | 35.09 | 77.84 | 69.63 | 0.019053 | 0.031374 | 0.031295 | 32 |
| 15 | 17.85 | 31.31 | 79.59 | 69.25 | 0.005811 | 0.027276 | 0.025604 | 23 |
| 16 | 24.36 | 26.16 | 68.26 | 66.59 | 0.007403 | 0.012136 | 0.010965 | 21 |
| 17 | 15.13 | 27.73 | 78.33 | 64.64 | 0.006061 | 0.014720 | 0.019778 | 26 |
| 18 | 14.88 | 26.75 | 74.34 | 65.15 | 0.002526 | 0.010617 | 0.012564 | 18 |
| 19 | 12.49 | 26.82 | 77.09 | 67.74 | 0.015494 | 0.025247 | 0.031365 | 34 |
| 20 | 17.63 | 21.05 | 74.88 | 66.05 | 0.004541 | 0.020507 | 0.019597 | 41 |
| 21 | 16.63 | 22.41 | 79.13 | 71.46 | 0.002541 | 0.014972 | 0.015390 | 28 |
| 22 | 15.26 | 16.59 | 76.37 | 63.93 | 0.001822 | 0.002990 | 0.003660 | 13 |
| 23 | 10.17 | 17.69 | 81.63 | 71.33 | 0.001552 | 0.016338 | 0.014583 | 23 |

L9 produced the largest joint KL (0.08222). L20 changed the most top tokens (41/224). At L12, V moved 2.52× as much as K, with only 72.51% of V energy in the best eight modes. The earlier LPI-327 3.25× observation motivated the experiment. The measured ratio varies by layer and workload. At L12, rank-8 V alone cost KL 0.06831 and 37 flips versus frozen K alone at 0.00947 and 15 flips. The combined development path with the original L0 update reached KL 0.26681 and 103/224 flips. Layer effects interact and cannot be summed. The repaired paired run isolates the aggregate deep-refresh penalty from the original L0 drift.

## Resource and execution evidence

Both workers ran sequentially on NVIDIA GeForce RTX 3080 Laptop GPU 0 with torch 2.15.0+cu132. The [primary launcher](run_schurdiff_s1.sh) and [follow-up launcher](repair/run.sh) use the requested host guard, 12 GiB minimum available memory, idle GPU check and 900 s outer timeout. The [monitor](monitor.py) enforces the 840 s bound, Xid subscription, hardware mask 0xc8 and 7.5 GiB ceiling. The follow-up also has a timeout based on the remaining budget. Both use the requested isolated venv, CUDA_VISIBLE_DEVICES=0, HF_HUB_OFFLINE=1 and PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True.

| Measurement | Frozen run | Follow-up |
|---|---:|---:|
| Guarded worker including startup and post check | 229.9020 s | 108.3095 s |
| NVML samples | 4598 | 2166 |
| Start / maximum / exit °C | 57 / 78 / 72 | 59 / 77 / 72 |
| Pauses at 78°C until ≤75°C | 8, about 4.00 s | 0 |
| Peak NVML MiB | 2188.94 | 2068.94 |
| Peak PyTorch allocation bytes | 1866321920 | 1748097536 |
| Xid events / sampled 0xc8 faults | 0 / 0 | 0 / 0 |
| Exit memory_allocated bytes | 0 | 0 |
| Post-exit nvidia-smi MiB | 2 | 2 |

Total measured process time **338.2116 s** including both loads, both fits, generation, primary scoring, audit forwards and cleanup. The CPU replay scores the separate repair trajectories. The GPU cooled between processes. Sampling targeted 20 Hz, with longest observed gaps of 365 and 116 ms. These are sampled checks with Xid event monitoring, so brief unobserved throttle conditions cannot be ruled out. The first wall comparison includes thermal pauses. Median B=4 time also fell about 19.35% versus ten rounds. No cloud service, external source or paid job was used. The synthesis names RTX PRO 6000 for A, while the request names H200. The failed gate authorizes neither.

## CPU replay and scope of proof

Run `./verify_schurdiff_s1.sh` from this directory. It invokes the standard-library [audit](audit.py) in isolated modes `-I -B`, `-I -O -B` and `-I -B -W error`. It checks content hashes, splits, the fit schedule record, all predicted IDs against targets, commit permutations, paired order, exact tests, hardware traces and repaired cache identity. It does not need CUDA or load a model. It verifies saved evidence and does not independently regenerate GPU logits or guarantee continuous telemetry.

- [Exact algebra](algebra.py) recovers D4 determinant ratio 32761/20736 in both orders and stale overshoot 25/20736. The 65×65 rational Gram test checks a direct precision inverse and determinant at each of nine pivots with loading 1/10. A saved real GPU development trace checks all nine pivots and conditional diagonals against a CPU reconstruction and PACT against the literal gap scan.
- D7 gives equal binary marginals with total variation 1/2 between a perfectly dependent table and the independent product. The determinant proof certifies the algebra only. It cannot certify discrete token independence or correctness.
- [Verification log](verify.log) records **41/41** detected faults, zero bare assertions by AST, empty stderr and byte-identical stdout in all three modes. Mutations include executable update and statistical errors, contaminated splits, wrong counts, selector and timing boundaries, drift, Xid, mask and cleanup failures. Stdout SHA256 is `1fbc61d2c3746538272eb227f3d9ca00c899d093d6cbeb72c1d3f93100440c49`.
- [Primary results](results.json), [telemetry](telemetry.json), [repair results](repair/results.json), [repair telemetry](repair/telemetry.json), [fitted heads and bases](fit.safetensors) and [CPU replay](replay_schurdiff_s1.json) are local. Per-file loss is (65 − correct)/65. The GPU launchers protect existing result files. Reproduction on GPU requires a fresh copy without generated results and the same local input pins. CPU verification leaves the evidence unchanged.

**Disposition.** Stop Track A at Stage 1. The principal obstruction is selector quality against shuffled features and pure confidence. The exact cache repair is numerically sound on this workload with little steady-state benefit. The tested deep approximation adds runtime and loses accuracy.
