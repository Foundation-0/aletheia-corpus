# ASTRA-6 | Fused LUT4 decode, student covariance and paired birth

**Law-4 disposition**

| Part | Verdict | Decision |
|---|---|---|
| 1. LUT buffer routing | PASS | Ship the buffer-aware kernel with the basis regression test. The tested relabel error is zero. Both median speed gates pass. Dense cross-path equality fails outside the basis fixtures. |
| 2. Frozen LFM3 | PARTIAL | M2 wins on KL in all three source-specific studies. The U7 superiority claim is falsified. Merging studies on their final tokenizer reduces the count to one. |
| 3. Paired birth | PARTIAL | The zero-shock and descent claims pass. The broader promotion claim is falsified by imperfect graph accuracy. |

The scale-only M2 checkpoint gave the closest student approximation to the teacher. On 1,536 primary test targets it reduced forward KL from **0.173483634 to 0.146780126** nats per target, a **15.39%** reduction. M2 won 23 of 24 windows. The reflected update won zero against raw. For held-out likelihood the blind-pair receiver had the lowest aggregate NLL among the deployed arms. The rankings depend on the objective.

## Evidence and registration

The registration at [PREREGISTRATION.json](PREREGISTRATION.json) was frozen at 2026-12-30 03:40:01 UTC, before the first GPU admission at 03:41:26 UTC. Its SHA-256 is `b5a7ae92442e226e594a84c32697e3ba7bc8f8a4b29bf7f43405ce8297b383be`. It pins the raw files, BF16 teacher, raw conversion A, both releases, M2 slots, upstream gate, study plans, seeds, nulls, throughput thresholds and energy method. The separate mixed-nibble stress test is explicitly supplemental. All inference ran offline. No weights were published or existing release files modified.

### What counts as a lineage

Each evaluation has its own frozen sample frame, source-specific segmentation, fit, test run and separate cold process. The only shared model-side tokenizer is the one required by the fixed LFM3 vocabulary. No model, observer or threshold was selected using pooled results. The exact provenance DAG goes from the raw SHA-256 leaves through record and character offsets, ordered token IDs and split hashes to a frozen study hash and the matching warm/cold receipts. See [source pins](plans/sources.json), [WikiText](plans/wiki.json), [MBPP](plans/python.json) and [Arabic](plans/arabic.json).

| Source | Independent sampling unit and split family | Seed | Train / validation / test |
|---|---|---|---|
| Salesforce WikiText-2 raw | English paragraphs, whitespace word starts, official splits, later test paragraphs | 6109 | 48 / 8 / 8 |
| Google Research MBPP full | Python code only, lexical def/import starts, disjoint official task IDs | 6263 | 48 / 8 / 8 |
| Islamic scientific heritage | Ibn al-Baytar Arabic pharmacology text, Arabic letter runs, disjoint 60/20/20 bands | 6407 | 48 / 8 / 8 |

These are language-model likelihood tests. The historical text is not a clinical QA evaluation. Each primary window contains 64 targets, preceded by BOS and shifted right for scoring. The plans exclude shared 8-token spans between windows and with the previous v2 calibration and evaluation material. This checks exact overlap at the stated granularity. It cannot exclude unknown pretraining exposure. The larger WikiText supplements are separate from the 24 primary windows.

The registered equivalence relation merges canonical source IDs, any common raw hash, domain, source lexer, split family, plan or frozen study, transitively. The [upstream gate replay](LINEAGE_RECEIPT.json) uses the pinned implementation and the exact saved KL contrasts. Both gates count three qualifying evaluations. Three relabeled splits of one root give one class and `insufficient` locally, equivalent to the upstream `vetoed_single_lineage`. Pooling selection under one shared study ID also gives one class. The fair-sign enumeration passes 1/8 assignments for independent studies and 0/8 for clones.

**Scope sensitivity.** The Savant prose also describes merging on any shared tokenizer. Under that stricter interpretation the common LFM3 encoding collapses support to **1/3**, even with different upstream lexers. These are three prospectively frozen source-specific studies under the executable inbound gate, with a common protocol, model and operator. They do not constitute three independent laboratories or three independently trained models. This distinction limits the promotion claim.

## Part 1 | Fix and boundary of bitwise equivalence

Local `silikernels` HEAD `9ce31a26ef9e23c345f77f5ec069b504962714b2` lacked the study. The local PR 82 study deliverable's `runtime.py` and the HF v2 `lut4.py` have identical SHA-256 `a6ad651276b996139c37b02da9d1495f51dadb7b96faa6dc277dbc362cf28f6d`. The v1 loader has the same affected body. The fitting module and large-prefill expansion already honor the LUT. The release's small-batch Triton kernel embedded Gaussian constants in PTX. Its dispatch omitted the buffer.

The [kernels patch](kernel/runtime.py.patch) and [release patch](kernel/lut4.py.patch) remove that hardcoded lookup. They pass the contiguous LUT every time and use the low and high nibbles to load the two entries. The FP16 product rounding, FP32 accumulation and Walsh shuffle remain unchanged. [Patch checks](kernel/PATCH_CHECK.txt) applied both diffs to isolated copies and compared the outputs byte for byte. Custom LUTs remain nonpersistent buffers and must be restored on load. All student passes here reinstall the matching swap after loading.

For unit scales, all-positive signs, constant code 2 and x₀ = 1/8, the zero Walsh character sums 64 identical half-precision levels. The exact output is BF16(8 × −1.6181640625) / 8 = **−207/128**. After the 2 ↔ 13 relabel the original GPU code still looked up the Gaussian level at 13 and produced **+207/128** on all 16 rows. The absolute residual was **207/64**. The patched path and CPU agree with the rational result. The [standalone test](kernel/test_relabel.py) covers 108 matrices, 1,728 outputs, 24 seeded permutations plus default, swap and an edited table, with zero scales and half subnormals. All passed bitwise.

The [supplemental mixed-byte test](receipts/mixed.json) uses 256 different packed bytes, four Walsh positions, mixed signs and scales, the identity labeling and 24 permutations. It produced zero CPU or GPU basis mismatches against the exact oracle. On a dense BF16 input, both CPU and GPU also preserved their own results under every relabeling. **General cross-path bitwise equality fails** on that same dense input. Eight of 64 outputs differ between CPU and GPU, with maximum absolute difference 0.0625. CPU rounds expanded weights to BF16 before the linear operation. The fused path transforms the activation and accumulates products in FP32. The PASS applies to the registered basis, relabeling and median speed gates. Do not advertise bitwise agreement for arbitrary dense inputs.

With a normalized block (±8, 0, …, 0), the existing lower-bin quantizer yields first bytes 0x7f and 0x70, choosing code 7 for all 63 zeros in both orientations. The fitted scale is 329/128. The exact oddness error is **10647/2048**. Choosing the opposite tie direction when the first nonzero coordinate changes sign makes the codes complementary and gives zero on this witness. A sign-independent choice at zero cannot complement itself in a 16-level codebook. The experiment leaves the default quantizer and checkpoint format intact.

Cached single-token decoding used 16 warmup steps, fresh 64-token prefill, 96 greedy tokens and AB/BA/AB order. All 288 generated token comparisons matched. Fixed/original rates were 101.584%, 100.217% and 90.550%. Median retention was **100.217%**, above the frozen 95% gate. The slower third pair rules out a per-run guarantee. The separate CUDA-graph bank of 153 projections retained **117.455%** at the median. See Appendix A for timing and power. Neither result establishes an energy advantage.

## Part 2 | Frozen receiver comparison

The BF16 teacher is LiquidAI/LFM3-1.7B revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. A and v2 both occupy 1,304,068,752 bytes. The [evaluation](braid2.py) checked every tensor, found changes only to 153 FP16 scale tensors, and checked these against the original M2 slot file. Every M2 deployment uses exactly the same inference operations as A, with **0 additional weight bytes and 0 additional inference FLOPs**. V1 was inspected and pinned. It is not one of the seven requested arms.

M2 is the released two-pass Jacobi fit with local teacher targets on student inputs and updates constrained to stored group scales. It was frozen before these studies. The extra calibration diagnostic solves the unconstrained centered equation b = −Cov(Wₜ(Xₛ−Xₜ), Xₛ) G⁻¹ on 32 rows of the last feed-forward w1 projection, using a ridge of 10⁻⁵ times the mean Gram diagonal. Appendix B reports the normal-equation residual and in-sample MSE. That diagnostic does not add a dense map to the deployed model.

All primary student projections use the corrected fused dispatch, batch four with one cached position per step. Calibration, validation and supplemental WikiText use batched prefill. The shared, tied output matrix was checked against BF16. The output head is evaluated in chunks of at most 64 positions. The oracle is the teacher itself, giving zero forward KL by construction. Its NLL is a reference and can be exceeded on these particular labels.

The [receiver code](receivers.py) operates immediately before the tied head. EMA, blind pair and U7 each store 4,096 FP32 numbers (16,384 bytes). This matches stored coefficient bytes. EMA and U7 use repeated constants and maintain temporal state, so learned degrees of freedom and runtime costs differ. The blind receiver fits 1,024 independent real 2 × 2 maps using (C + λI)(S + λI)⁻¹ with λ equal to 1% of the mean pair diagonal. EMA assigns 2% weight to the previous state.

U7 starts at m = p = 0 in 512 quaternion lanes, with ρ = 0.95, q = 1, r = min(0.10, 0.01(1 + mean(z²))) and u = cos(0.04) + i sin(0.04). Left multiplication in this plane acts on the two complex pairs of each quaternion. The implementation computes v = ρ²p + q, β = v/(v+r), p = (1−β)v, m = ρ(1−β)u ⊗ m + βz. It compares a serial FP64 recurrence to a doubling scan over the affine maps after the scalar gains are computed. The maximum discrepancy is **2.8421723 × 10⁻¹⁴**, below 10⁻¹². This is a fixed-axis instance of the quaternion observer.

The magnitude-matched reflection is 2A − M2 in the FP16 scale slots. The other nulls permute relative gains within each projection and reverse reliability in time. The reverse-time control is diagnostic because it sees future metadata. M2 passes the registered KL, reflection and storage gates. The extra Wiki2K and Wiki16K checks give **+27.4890 and +27.8145 pp** against the best of A, EMA and blind pair. These are fresh batched windows, not single contexts of 2K and 16K tokens.

The observer passed the numerical check but lost on pooled KL to both blind pair and M2. Braid improved over blind pair on all three KL means and lost to M2 on all three. Blind pair led the pooled likelihood comparison at PPL 56.3644, followed by braid at 56.6937 and M2 at 57.8655. The short-window results support an M2 fidelity gain only within the stated study scope. All 30 separate-process comparisons across the three studies and ten arms had zero differing BF16 words and max absolute error **0** over 1,966,080,000 logits. Shuffling relative gains beat raw in 1/24 windows. Reversing reliability beat the causal observer in 16/24, weakening the case for the chosen reliability model.

In the warm scoring runs, M2 measured 126.33 targets/s and 1.6346 targets/J versus 166.15 and 2.1467 for raw. On the cold reruns the rates were 155.30 and 164.23 targets/s respectively. These timings were collected in a fixed order under changing host load. The lack of extra model operations is a structural fact, and these measurements do not establish equal wall time or energy.

## Part 3 | What zero shock buys

The [birth harness](birth.py) uses the permitted compact language and structured-graph option. It pretrains a 64-hidden-unit GRU for 96 AdamW steps separately for each source and seed, freezes it and caches its features. Language examples predict byte 17 from the preceding 16 bytes of disjoint chunks. Each graph is a six-node directed adjacency encoded as six row masks. BFS supplies labels for reachability from 0 to 5. The graph branch receives the full transitive closure including the queried entry, computed independently by Boolean Floyd–Warshall and checked against BFS. This measures how a learned readout uses an exact graph lane. It cannot establish learned graph reasoning. The language branch uses a normalized 64-coordinate Walsh transform.

Each arm receives the same 128 minibatches of 64 byte targets and 64 graph queries. The paired arm computes F + (B₊ − B₋) in FP64 to avoid rounding F before subtraction. The two branches have identical independent parameter copies. Unpaired adds a single random branch. Global cosine gives the pair the last quarter of a schedule. Reset restarts cosine at full amplitude. The df_eff arm uses λ′ = 2λ + 1 = 1.02 in place of λ = 0.01 for displacement regularization. This tests the affine prescription in a cross-entropy experiment. The df_eff identity itself describes the simplified linear model. Extra controls are a static frozen backbone, a shuffled twin and a dead zero-output branch. The static reference measures a frozen baseline, with no extra static-width training.

All active arms start with η = 10⁻⁵ for the diagnostic update. The paired constant rate then uses 0.05. The loss is the equally weighted mean of byte and graph cross-entropy. The first-order term is exactly −2η‖Jᵀg‖². At finite η the observed change includes curvature. For affine branches the preregistered bound on that nonnegative remainder is η² times the task-weighted mean of ‖XJᵀg‖², with 10⁻¹² numerical slack. [The derivation](CAUSALITY.md) and exact rational quadratic example distinguish this test from a claim of exact equality at finite step size.

**Nine of nine paired initializations** preserved first-batch loss and held-out logits exactly. Every branch gradient was nonzero with exact opposite signs. The measured first-step loss changes ranged from −6.4388003 × 10⁻⁶ to −2.0647731 × 10⁻⁶. The largest absolute deviation from the linear term was **2.2557448 × 10⁻¹⁰** and every case passed its curvature bound. The unpaired branch had mean signed shock +0.0065492. The dead branch preserved the output with zero gradient.

Paired joint held-out loss averaged **1.3005937**, below reset cosine at 1.3248602, unpaired at 1.3267606, df_eff at 1.3694461 and global cosine at 1.3890714. Paired beat reset on loss in 9/9 runs. Only 5/9 comparisons were within the 5% wall-time band. The shuffled twin was close at 1.3026244 and won one seed on loss. Paired scored **8,839/9,216 (95.91%)** graph answers and 7,358.52 supervised targets/J on the cached-feature workload. No seed met the exact graph gate. Promotion therefore fails for all three sources, even though the zero-shock identity passes.

## Reproducibility and limits

The guarded runs used the RTX 3080 Laptop GPU, PyTorch 2.15.0+cu132, Triton 3.9.0 and Transformers 5.24.0. The optional causal-convolution extension was absent, so Transformers used its reference implementation in every arm. K-06 checked for Lean jobs and required an idle board and at least 10 GiB of available host RAM. The first WikiText cold admission was refused at 7.03 GiB. The unchanged guard admitted the retry after recovery. See [the admission receipt](receipts/wiki_cold_admission.log). The code initializes CUDA before resetting peak statistics and limits the PyTorch allocator to 79.5% of the device. Peak sampled usage was **4,221.19 MiB (4.1223 GiB)**. The largest reserved allocator peak was 3,932 MiB. Every completed process returned to zero live PyTorch bytes and **2 MiB** on the board.

The tracker reads NVML board power directly with monotonic timestamps, a nominal 10 ms sampling interval and endpoint samples around synchronized work. It integrates adjacent samples by the trapezoid rule. Average W = J / seconds, J/token = J / N, tokens/J = N / J, Wh/run = J / 3,600. The [telemetry manifest](TELEMETRY.sha256) binds the raw traces and summaries. No idle subtraction or control of thermals, clock policy or competing CPU load was attempted. Short head-only trials can span few independent power readings. Interpret these numbers as receipts, especially for the birth controls.

The stdlib-only checker recomputes the original PTX levels, round-to-even rational fixture outputs and tie gap. It verifies the exact morphism, transitive source and duplicate controls, independent test gains, full logit digests, scan thresholds, per-arm NVML integrations and nine GPU JSON checksums. All **37 adversarial mutations** were rejected. There are zero bare asserts. Python modes `-I -B`, `-I -O -B` and `-I -B -W error` returned 0 with empty stderr and identical 554-byte stdout, SHA-256 `444dd9da540ed2823a42594f3fbc102818127c915d903dbb82f73a5bc139525e`. Verifier success certifies the receipts and gate decisions, including negative outcomes.

For reproduction see [README](README.md), [the exact verifier](verify_astra06_braid23.py), [three-mode log](r4/parity.log), [patch handoff](kernel/README.md) and [SHA256SUMS](SHA256SUMS). No remote repository was modified.

## A. Paired throughput and NVML receipts

A is the original Gaussian kernel. B uses the fixed buffer with a matching 2 ↔ 13 swap. Each bank unit replays all 153 projections at batch one. Only the cached rows measure autoregressive tokens.

| Scope | Pair | Path | ms/unit | s | units/s | W | J/unit | units/J | Wh |
|---|---|---|---|---|---|---|---|---|---|
| cached | 1 | A | 22.83674 | 2.19233 | 43.789 | 58.353 | 1.33258333 | 0.7504 | 0.0355356 |
| cached | 1 | B | 22.48072 | 2.15815 | 44.483 | 60.420 | 1.35828127 | 0.7362 | 0.0362208 |
| cached | 2 | B | 22.41269 | 2.15162 | 44.618 | 59.423 | 1.33183431 | 0.7508 | 0.0355156 |
| cached | 2 | A | 22.46132 | 2.15629 | 44.521 | 61.914 | 1.39067294 | 0.7191 | 0.0370846 |
| cached | 3 | A | 23.42458 | 2.24876 | 42.690 | 62.600 | 1.46638280 | 0.6820 | 0.0391035 |
| cached | 3 | B | 25.86913 | 2.48344 | 38.656 | 58.529 | 1.51410533 | 0.6605 | 0.0403761 |
| bank | 1 | A | 6.75934 | 1.29779 | 147.943 | 63.873 | 0.43174046 | 2.3162 | 0.0230262 |
| bank | 1 | B | 5.82292 | 1.11800 | 171.735 | 79.298 | 0.46174880 | 2.1657 | 0.0246266 |
| bank | 2 | B | 5.83014 | 1.11939 | 171.523 | 79.877 | 0.46569435 | 2.1473 | 0.0248370 |
| bank | 2 | A | 6.84778 | 1.31477 | 146.033 | 79.859 | 0.54685870 | 1.8286 | 0.0291658 |
| bank | 3 | A | 6.86459 | 1.31800 | 145.675 | 79.826 | 0.54797579 | 1.8249 | 0.0292254 |
| bank | 3 | B | 5.84333 | 1.12192 | 171.135 | 79.856 | 0.46662419 | 2.1431 | 0.0248866 |

## B. Full-vocabulary LFM3 scores and energy

Each lineage contributes 512 test targets. Aggregates pool tokens and joules, sum wall time and take exp of the pooled NLL. Cold is the maximum absolute logit difference over all targets and 128,000 vocabulary entries. Each time interval includes cached backbone, receiver where applicable and chunked head. It excludes calibration, disk I/O, scoring and the cold replay.

### Pooled

| Arm | KL | NLL | PPL | Cold | s | tok/s | W | J/tok | tok/J | Wh |
|---|---|---|---|---|---|---|---|---|---|---|
| raw_lut4 | 0.173483634 | 4.1176717 | 61.41608 | 0.0 | 9.24450 | 166.153 | 77.400 | 0.46583322 | 2.1467 | 0.1987555 |
| ema_ctrl | 0.172949818 | 4.1050778 | 60.64746 | 0.0 | 9.60946 | 159.842 | 74.914 | 0.46867186 | 2.1337 | 0.1999667 |
| blind_pair | 0.175330070 | 4.0318384 | 56.36444 | 0.0 | 10.54622 | 145.645 | 78.040 | 0.53582683 | 1.8663 | 0.2286194 |
| u7_observer | 0.175665977 | 4.0942377 | 59.99359 | 0.0 | 10.27018 | 149.559 | 77.458 | 0.51790782 | 1.9308 | 0.2209740 |
| m2_cov | 0.146780126 | 4.0581212 | 57.86549 | 0.0 | 12.15863 | 126.330 | 77.287 | 0.61178303 | 1.6346 | 0.2610274 |
| braid_obs_m2 | 0.151147267 | 4.0376635 | 56.69372 | 0.0 | 13.07072 | 117.515 | 75.536 | 0.64278102 | 1.5557 | 0.2742532 |
| oracle_frame | 0.000000000 | 4.0392956 | 56.78633 | 0.0 | 8.06189 | 190.526 | 63.239 | 0.33191781 | 3.0128 | 0.1416183 |
| reflected_null | 0.272962106 | 4.2183321 | 67.92011 | 0.0 | 12.86897 | 119.357 | 77.481 | 0.64915375 | 1.5405 | 0.2769723 |
| shuffled_null | 0.195186263 | 4.1318443 | 62.29270 | 0.0 | 12.65503 | 121.375 | 74.312 | 0.61225693 | 1.6333 | 0.2612296 |
| reversed_null | 0.175090843 | 4.1027858 | 60.50862 | 0.0 | 12.83956 | 119.630 | 73.431 | 0.61381899 | 1.6291 | 0.2618961 |

### Wiki

| Arm | KL | NLL | PPL | Cold | s | tok/s | W | J/tok | tok/J | Wh |
|---|---|---|---|---|---|---|---|---|---|---|
| raw_lut4 | 0.096658641 | 4.1686218 | 64.62633 | 0.0 | 3.04602 | 168.088 | 79.830 | 0.47492942 | 2.1056 | 0.0675455 |
| ema_ctrl | 0.096280687 | 4.1633034 | 64.28353 | 0.0 | 3.05848 | 167.403 | 79.900 | 0.47728992 | 2.0952 | 0.0678812 |
| blind_pair | 0.101432796 | 4.1264905 | 61.96009 | 0.0 | 3.05765 | 167.449 | 79.666 | 0.47576066 | 2.1019 | 0.0676637 |
| u7_observer | 0.098812689 | 4.1579751 | 63.94192 | 0.0 | 3.06743 | 166.915 | 79.270 | 0.47491427 | 2.1056 | 0.0675434 |
| m2_cov | 0.071866433 | 4.0973928 | 60.18317 | 0.0 | 4.57531 | 111.905 | 77.684 | 0.69419422 | 1.4405 | 0.0987298 |
| braid_obs_m2 | 0.075953161 | 4.0883655 | 59.64233 | 0.0 | 5.43795 | 94.153 | 73.374 | 0.77930322 | 1.2832 | 0.1108342 |
| oracle_frame | 0.000000000 | 4.1114044 | 61.03237 | 0.0 | 2.16142 | 236.881 | 75.806 | 0.32001698 | 3.1248 | 0.0455135 |
| reflected_null | 0.182278125 | 4.2806248 | 72.28559 | 0.0 | 5.00481 | 102.302 | 77.574 | 0.75829066 | 1.3188 | 0.1078458 |
| shuffled_null | 0.109697086 | 4.1858289 | 65.74798 | 0.0 | 5.73593 | 89.262 | 74.624 | 0.83601511 | 1.1962 | 0.1188999 |
| reversed_null | 0.098338212 | 4.1590641 | 64.01159 | 0.0 | 5.69471 | 89.908 | 67.811 | 0.75422735 | 1.3259 | 0.1072679 |

### Python

| Arm | KL | NLL | PPL | Cold | s | tok/s | W | J/tok | tok/J | Wh |
|---|---|---|---|---|---|---|---|---|---|---|
| raw_lut4 | 0.127752910 | 1.9523367 | 7.04513 | 0.0 | 3.15145 | 162.465 | 75.885 | 0.46708445 | 2.1409 | 0.0664298 |
| ema_ctrl | 0.127757036 | 1.9413999 | 6.96850 | 0.0 | 3.31759 | 154.329 | 69.665 | 0.45140811 | 2.2153 | 0.0642003 |
| blind_pair | 0.125358464 | 1.8825465 | 6.57021 | 0.0 | 3.05023 | 167.856 | 76.973 | 0.45856720 | 2.1807 | 0.0652184 |
| u7_observer | 0.127958765 | 1.9218503 | 6.83359 | 0.0 | 3.12393 | 163.896 | 76.044 | 0.46397618 | 2.1553 | 0.0659877 |
| m2_cov | 0.109158845 | 1.9026414 | 6.70358 | 0.0 | 3.13268 | 163.438 | 77.322 | 0.47309302 | 2.1137 | 0.0672843 |
| braid_obs_m2 | 0.110775469 | 1.8748342 | 6.51974 | 0.0 | 3.09498 | 165.429 | 77.436 | 0.46808943 | 2.1363 | 0.0665727 |
| oracle_frame | 0.000000000 | 1.8794759 | 6.55007 | 0.0 | 3.01372 | 169.889 | 57.359 | 0.33762662 | 2.9619 | 0.0480180 |
| reflected_null | 0.193079196 | 2.0211697 | 7.54715 | 0.0 | 3.31461 | 154.468 | 77.422 | 0.50122117 | 1.9951 | 0.0712848 |
| shuffled_null | 0.152439970 | 1.9716240 | 7.18233 | 0.0 | 3.20008 | 159.996 | 73.583 | 0.45990334 | 2.1744 | 0.0654085 |
| reversed_null | 0.127697141 | 1.9342963 | 6.91917 | 0.0 | 3.44814 | 148.486 | 77.538 | 0.52219394 | 1.9150 | 0.0742676 |

### Arabic

| Arm | KL | NLL | PPL | Cold | s | tok/s | W | J/tok | tok/J | Wh |
|---|---|---|---|---|---|---|---|---|---|---|
| raw_lut4 | 0.296039352 | 6.2320565 | 508.80078 | 0.0 | 3.04703 | 168.033 | 76.536 | 0.45548580 | 2.1955 | 0.0647802 |
| ema_ctrl | 0.294811730 | 6.2105302 | 497.96518 | 0.0 | 3.23339 | 158.348 | 75.582 | 0.47731755 | 2.0950 | 0.0678852 |
| blind_pair | 0.299198950 | 6.0864781 | 439.86950 | 0.0 | 4.43834 | 115.358 | 77.654 | 0.67315262 | 1.4855 | 0.0957373 |
| u7_observer | 0.300226476 | 6.2028875 | 494.17392 | 0.0 | 4.07882 | 125.527 | 77.178 | 0.61483302 | 1.6265 | 0.0874429 |
| m2_cov | 0.259315100 | 6.1743293 | 480.26080 | 0.0 | 4.45064 | 115.040 | 76.854 | 0.66806187 | 1.4969 | 0.0950132 |
| braid_obs_m2 | 0.266713172 | 6.1497907 | 468.61931 | 0.0 | 4.53779 | 112.830 | 76.832 | 0.68095041 | 1.4685 | 0.0968463 |
| oracle_frame | 0.000000000 | 6.1270065 | 458.06289 | 0.0 | 2.88674 | 177.363 | 59.968 | 0.33810982 | 2.9576 | 0.0480867 |
| reflected_null | 0.443528998 | 6.3532018 | 574.32867 | 0.0 | 4.54955 | 112.539 | 77.421 | 0.68794941 | 1.4536 | 0.0978417 |
| shuffled_null | 0.323421732 | 6.2380799 | 511.87474 | 0.0 | 3.71902 | 137.671 | 74.460 | 0.54085233 | 1.8489 | 0.0769212 |
| reversed_null | 0.299237175 | 6.2149971 | 500.19451 | 0.0 | 3.69671 | 138.501 | 78.258 | 0.56503566 | 1.7698 | 0.0803606 |

### Window and covariance diagnostics

R equals (reflected KL − raw KL) / |M2 KL − raw KL|. Counts are strict KL wins out of eight. The centered solve uses 3,072 calibration positions and 32 teacher output rows of the last feedforward input projection. MSE is measured on those calibration positions.

| Study | ΔKL | Drop_% | M2<raw | Ref<raw | Ref<M2 | Shuffle<raw | Reverse<U7 | R | MSE_pre | MSE_post | Max_residual |
|---|---|---|---|---|---|---|---|---|---|---|---|
| wiki | 0.024792207 | 25.6492 | 8 | 0 | 0 | 0 | 6 | 3.45348 | 0.013113 | 0.00252374 | 1.56125e-16 |
| python | 0.018594065 | 14.5547 | 7 | 0 | 0 | 1 | 6 | 3.51329 | 0.0223246 | 0.00382198 | 1.94289e-16 |
| arabic | 0.036724252 | 12.4052 | 8 | 0 | 0 | 0 | 4 | 4.01614 | 0.0138336 | 0.00262514 | 6.93889e-16 |

### Validation and supplementary WikiText

All columns are forward KL. The two extra WikiText columns use the table-aware batched prefill path on fresh test spans. They contain 8 × 256 and 32 × 512 independent contexts respectively. The pp columns use 100 × (best control KL − arm KL) / raw KL, with the best taken across raw, EMA and blind pair.

| Arm | Wiki_val | Python_val | Arabic_val | Wiki2K | Wiki16K | pp_2K | pp_16K |
|---|---|---|---|---|---|---|---|
| raw_lut4 | 0.13771023 | 0.14023354 | 0.28016242 | 0.116862534 | 0.103255024 | 0.0000 | 0.0000 |
| ema_ctrl | 0.13878287 | 0.13762972 | 0.27730665 | 0.116914178 | 0.103586474 | -0.0442 | -0.3210 |
| blind_pair | 0.14445835 | 0.13461572 | 0.28392879 | 0.120679816 | 0.108056724 | -3.2665 | -4.6503 |
| u7_observer | 0.14293245 | 0.13701826 | 0.28233166 | 0.119812137 | 0.106311658 | -2.5240 | -2.9603 |
| m2_cov | 0.10143539 | 0.12532130 | 0.23272150 | 0.084738201 | 0.074535195 | 27.4890 | 27.8145 |
| braid_obs_m2 | 0.10777315 | 0.12577892 | 0.23833150 | 0.089260602 | 0.078654069 | 23.6191 | 23.8254 |
| oracle_frame | 0.00000000 | 0.00000000 | 0.00000000 | 0.000000000 | 0.000000000 | 100.0000 | 100.0000 |
| reflected_null | 0.25004849 | 0.19554343 | 0.42014991 | 0.225062089 | 0.198197771 | -92.5870 | -91.9498 |
| shuffled_null | 0.15736632 | 0.15651208 | 0.30494913 | 0.133847946 | 0.116949379 | -14.5345 | -13.2627 |
| reversed_null | 0.14188239 | 0.13735726 | 0.28123977 | 0.119011143 | 0.105717345 | -1.8386 | -2.3847 |

### Observer checks

Each entry gives the maximum absolute FP64 discrepancy between serial recurrence and doubling scan. The last column is the maximum contraction factor across the three applications.

| Study | U7 | Braid | Reversed | α_max |
|---|---|---|---|---|
| wiki | 7.119292e-15 | 3.580362e-15 | 7.108896e-15 | 0.0863636364 |
| python | 3.580362e-15 | 3.552822e-15 | 3.580362e-15 | 0.0863636364 |
| arabic | 1.423858e-14 | 2.842171e-14 | 2.842172e-14 | 0.0863636364 |

## C. Paired birth and controls

All nine backbone runs use 2,048 training graphs and 1,024 held-out graphs. Each timed arm processes 16,384 supervised targets, half byte predictions and half binary queries. Timing covers the cached-feature training loop. Static only evaluates loss. Each row below pools all nine runs with equal weight per run. KL compares frozen pre-birth byte predictions to the final byte predictions. Graph calibration uses binary Brier score.

| Arm | ΔL₀_mean | Joint | Byte_NLL | Byte_PPL | KL | Graph_NLL | Correct/9216 | Brier | s | targets/s | W | J/target | targets/J | Wh |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| static | 0 | 1.4062081 | 2.5262205 | 12.50615 | 0.00000000 | 0.286196 | 8069 | 0.088378 | 0.03940 | 3742483.549 | 32.741 | 0.00000875 | 114306.4641 | 0.0003583 |
| unpaired | 0.0065492382 | 1.3267606 | 2.5023904 | 12.21165 | 0.02653241 | 0.151131 | 8612 | 0.045987 | 0.41893 | 351983.877 | 32.944 | 0.00009360 | 10684.2093 | 0.0038337 |
| global_cosine | 0 | 1.3890714 | 2.5195420 | 12.42291 | 0.00390433 | 0.258601 | 8170 | 0.079923 | 0.59981 | 245839.637 | 32.986 | 0.00013418 | 7452.8294 | 0.0054959 |
| reset_cosine | 0 | 1.3248602 | 2.5014609 | 12.20030 | 0.02409751 | 0.148259 | 8626 | 0.045101 | 0.60431 | 244006.563 | 32.958 | 0.00013507 | 7403.6695 | 0.0055324 |
| df_eff | 0 | 1.3694461 | 2.5137610 | 12.35130 | 0.01077553 | 0.225131 | 8304 | 0.069518 | 0.58753 | 250977.175 | 33.046 | 0.00013167 | 7594.8162 | 0.0053932 |
| paired | 0 | 1.3005937 | 2.4979133 | 12.15710 | 0.03845578 | 0.103274 | 8839 | 0.030209 | 0.60290 | 244579.416 | 33.238 | 0.00013590 | 7358.5158 | 0.0055663 |
| shuffled | 0.011137535 | 1.3026244 | 2.5009636 | 12.19424 | 0.04039626 | 0.104285 | 8828 | 0.030539 | 0.60634 | 243189.167 | 33.192 | 0.00013649 | 7326.6598 | 0.0055905 |
| dead | 0 | 1.4062081 | 2.5262205 | 12.50615 | 0.00000000 | 0.286196 | 8069 | 0.088378 | 0.71838 | 205262.787 | 33.247 | 0.00016197 | 6173.8646 | 0.0066344 |

### First step on the paired arm

The bound is the finite-step curvature allowance before the 10⁻¹² numerical tolerance. Held errors count unequal FP64 logits at birth. The unpaired shock is the signed change in the first minibatch loss.

| Study | Seed | ΔL₀ | Held_errors | ‖Jᵀg‖² | Linear | Actual | Remainder | Bound | Unpaired_ΔL₀ |
|---|---|---|---|---|---|---|---|---|---|
| wiki | 6061 | 0.0 | 0 | 1.8073418751e-01 | -3.6146837501e-06 | -3.6146709563e-06 | 1.2793814277e-11 | 1.7654146864e-10 | 0.0112900 |
| wiki | 6067 | 0.0 | 0 | 1.9305954089e-01 | -3.8611908178e-06 | -3.8611682738e-06 | 2.2544042501e-11 | 1.9963468348e-10 | 0.0020714 |
| wiki | 6073 | 0.0 | 0 | 2.5777581395e-01 | -5.1555162789e-06 | -5.1554602558e-06 | 5.6023117792e-11 | 3.8160486489e-10 | 0.0223966 |
| python | 6061 | 0.0 | 0 | 1.9980813636e-01 | -3.9961627272e-06 | -3.9961383427e-06 | 2.4384518383e-11 | 1.9928734450e-10 | 0.0061713 |
| python | 6067 | 0.0 | 0 | 2.5548598956e-01 | -5.1097197912e-06 | -5.1097041740e-06 | 1.5617160117e-11 | 2.1058094060e-10 | 0.0135188 |
| python | 6073 | 0.0 | 0 | 1.0323901312e-01 | -2.0647802625e-06 | -2.0647730514e-06 | 7.2110496607e-12 | 4.6292960418e-11 | 0.0003070 |
| arabic | 6061 | 0.0 | 0 | 1.5070386854e-01 | -3.0140773707e-06 | -3.0140586519e-06 | 1.8718826467e-11 | 1.8683678699e-10 | -0.0016937 |
| arabic | 6067 | 0.0 | 0 | 1.9651778581e-01 | -3.9303557161e-06 | -3.9302758785e-06 | 7.9837579064e-11 | 2.3047219135e-10 | 0.0096392 |
| arabic | 6073 | 0.0 | 0 | 3.2195129199e-01 | -6.4390258398e-06 | -6.4388002653e-06 | 2.2557447433e-10 | 5.1161846685e-10 | -0.0047575 |

### Held-out results by seed

Each cell gives joint held-out loss and correct graph answers out of 1,024. Joint loss averages byte and graph cross-entropy. Each run uses the same tasks and batches across all eight arms.

| Study | Seed | static | unpaired | global_cosine | reset_cosine | df_eff | paired | shuffled | dead |
|---|---|---|---|---|---|---|---|---|---|
| wiki | 6061 | 1.626537 · 893 | 1.552472 · 959 | 1.608826 · 901 | 1.548943 · 964 | 1.594282 · 919 | 1.532704 · 993 | 1.534313 · 992 | 1.626537 · 893 |
| wiki | 6067 | 1.624115 · 914 | 1.532703 · 965 | 1.598578 · 922 | 1.531161 · 965 | 1.572381 · 932 | 1.497053 · 992 | 1.503416 · 988 | 1.624115 · 914 |
| wiki | 6073 | 1.655068 · 893 | 1.577958 · 962 | 1.637190 · 909 | 1.574053 · 958 | 1.623523 · 922 | 1.558269 · 978 | 1.560857 · 978 | 1.655068 · 893 |
| python | 6061 | 1.505420 · 903 | 1.443932 · 965 | 1.494138 · 912 | 1.447230 · 966 | 1.477497 · 930 | 1.428120 · 994 | 1.429110 · 990 | 1.505420 · 903 |
| python | 6067 | 1.548465 · 874 | 1.450696 · 957 | 1.523613 · 895 | 1.444060 · 957 | 1.494590 · 919 | 1.418053 · 985 | 1.424300 · 983 | 1.548465 · 874 |
| python | 6073 | 1.526818 · 899 | 1.454582 · 960 | 1.515651 · 910 | 1.458657 · 959 | 1.496774 · 927 | 1.431917 · 974 | 1.431130 · 974 | 1.526818 · 899 |
| arabic | 6061 | 1.060876 · 887 | 0.991467 · 938 | 1.048935 · 897 | 0.986400 · 942 | 1.035696 · 910 | 0.958348 · 964 | 0.958761 · 963 | 1.060876 · 887 |
| arabic | 6067 | 1.056114 · 906 | 0.973620 · 961 | 1.034517 · 914 | 0.962719 · 964 | 1.019110 · 924 | 0.947633 · 986 | 0.948454 · 986 | 1.056114 · 906 |
| arabic | 6073 | 1.052459 · 900 | 0.963416 · 945 | 1.040194 · 910 | 0.970519 · 951 | 1.011162 · 921 | 0.933247 · 973 | 0.933278 · 974 | 1.052459 · 900 |

### Paired arm against the strongest static or learning-rate control

The control minimizes joint loss across static, global cosine tail and reset cosine. A win also requires all 1,024 answers correct and the paired time within 5% of that control.

| Study | Seed | Byte_train | Byte_test | Paired_NLL | Paired_s | W | targets/J | Control | Δloss_control−paired | Time_ratio | Pass |
|---|---|---|---|---|---|---|---|---|---|---|---|
| wiki | 6061 | 771 | 127 | 2.9706655 | 0.066007 | 22.708 | 10930.699 | reset_cosine | 0.01623935 | 1.0021 | False |
| wiki | 6067 | 771 | 127 | 2.8941769 | 0.067630 | 29.133 | 8315.666 | reset_cosine | 0.03410747 | 1.0039 | False |
| wiki | 6073 | 771 | 127 | 3.0173707 | 0.064527 | 35.791 | 7094.200 | reset_cosine | 0.01578337 | 0.9866 | False |
| python | 6061 | 472 | 93 | 2.7618535 | 0.056850 | 34.977 | 8239.632 | reset_cosine | 0.01911009 | 0.9808 | False |
| python | 6067 | 472 | 93 | 2.7383868 | 0.065050 | 35.680 | 7059.058 | reset_cosine | 0.02600746 | 0.9299 | False |
| python | 6073 | 472 | 93 | 2.7649587 | 0.064997 | 35.082 | 7185.203 | reset_cosine | 0.02673941 | 0.9023 | False |
| arabic | 6061 | 865 | 138 | 1.7828548 | 0.078965 | 35.584 | 5830.932 | reset_cosine | 0.02805234 | 1.0765 | False |
| arabic | 6067 | 865 | 138 | 1.7997063 | 0.073497 | 34.695 | 6425.189 | reset_cosine | 0.01508601 | 1.1258 | False |
| arabic | 6073 | 865 | 138 | 1.7512469 | 0.065374 | 35.346 | 7090.492 | reset_cosine | 0.03727269 | 0.9745 | False |

## D. Guard and teardown

Memory is in MiB. NVML values are sampled, while allocator peaks are high-water marks. Live bytes are taken after releasing tensors and emptying the allocator. Each log records the final process-exit check.

| Receipt | Peak_allocated | Peak_reserved | NVML_peak | Live_bytes | Post_exit |
|---|---|---|---|---|---|
| arabic_cold | 3736.97 | 3756.00 | 4085.19 | 0 | 2 |
| arabic_warm | 3763.09 | 3872.00 | 4121.19 | 0 | 2 |
| birth | 36.61 | 68.00 | 585.19 | 0 | 2 |
| kernel | 2555.74 | 2582.00 | 3081.19 | 0 | 2 |
| mixed | 0.01 | 2.00 | 469.19 | 0 | 2 |
| python_cold | 3736.97 | 3756.00 | 4085.19 | 0 | 2 |
| python_warm | 3763.09 | 3872.00 | 4121.19 | 0 | 2 |
| wiki_cold | 3736.97 | 3756.00 | 4085.19 | 0 | 2 |
| wiki_warm | 3835.23 | 3932.00 | 4221.19 | 0 | 2 |
