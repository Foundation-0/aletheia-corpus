# ASTRA-74 · Margin-gated C₃ and K₄ competing-edge adjudication

**PARTIAL · KG-1 and KG-4 passed. KG-2 and KG-3 failed.** The single guarded RTX 3080 run completed. The combined operator missed the preregistered accuracy requirements. The CPU replay and both checksum manifests passed.

Adding K₄ improved T1–T3 from **191/648 to 320/648** against the same calibrated unary gate, with 131 gains and two losses. Edit accuracy rose from **1/216 to 42/216**. On DOC the tournament chose the right edge in **72/72** cases, yet upstream errors left **50/72** correct end-to-end. OOD had no competing keys, and the dev-selected threshold sent **860/876** edges to C₃. The resulting **279/360** matched unconditional C₃. The ln 2 control reached **316/360**, still eight short of the gate.

The preregistered resource gate passed with **3,117,725,184 B** peak CUDA allocation at every OOD length and **107.551 ms** mean latency at 524,288 tokens. The corresponding NVML board memory peak was **3,517.25 MiB**. A 3,300 MiB cap on whole-board usage would fail. The experiment uses the frozen **Qwen2.5-1.5B-Instruct** checkpoint identified by the predecessor artifacts, which conflicts with the model name in the brief. Timings cover queries on precomputed graph tapes.

## Gate decisions

| Gate | Verdict | Observed against the preregistered requirement |
|---|---|---|
| KG-1 | PASS | 0 rational residual, 117/117 killed, 3× R4, 0 added weight bytes, frozen parity |
| KG-2 | FAIL | Full 50/72 vs ≥60, isolated 72/72 vs ≥70. Both had zero decoys (≤2) and zero order changes (required). |
| KG-3 | FAIL | Short 320/648 vs ≥540, edits 42/216 vs ≥175, OOD 279/360 vs ≥324, 512K 56/72 vs ≥68 |
| KG-4 | PASS | 2,973.294 MiB ≤3,300, 0 B range, 107.551 ms vs <150, 1/648 null vs ≤2, NVML verified, 2 MiB after teardown vs <50 |

## Live RTX 3080 results

Entries are correct answers divided by the full population. The last column is the sole primary arm, MGC3 at τ = 4 with K4-COMPETE. Edit cases are included in T1–T3. OOD requires the query parse to be correct. Scrambled rows count accidental hits, where lower is better.

| Population | FIXED | C3-ISO | MGC3 ln 2 | MGC3 τ = 4 | MGC3 + K4 |
|---|---:|---:|---:|---:|---:|
| DOC-FRAME-72 | 37/72 | 45/72 | 45/72 | 45/72 | 50/72 |
| T1 | 60/216 | 50/216 | 60/216 | 50/216 | 76/216 |
| T2 | 68/216 | 65/216 | 68/216 | 65/216 | 98/216 |
| T3 | 72/216 | 77/216 | 72/216 | 76/216 | 146/216 |
| T1–T3 | 200/648 | 192/648 | 200/648 | 191/648 | 320/648 |
| edit_stress | 0/216 | 1/216 | 0/216 | 1/216 | 42/216 |
| OOD-58 | 311/360 | 279/360 | 316/360 | 279/360 | 279/360 |
| OOD 16,384 | 67/72 | 58/72 | 66/72 | 58/72 | 58/72 |
| OOD 65,536 | 59/72 | 53/72 | 59/72 | 53/72 | 53/72 |
| OOD 131,072 | 63/72 | 54/72 | 64/72 | 54/72 | 54/72 |
| OOD 262,144 | 58/72 | 58/72 | 65/72 | 58/72 | 58/72 |
| OOD 524,288 | 64/72 | 56/72 | 62/72 | 56/72 | 56/72 |
| Scrambled_Null short | 1/648 | 1/648 | 1/648 | 1/648 | 1/648 |

### DOC isolation and order

| Arm | Full /72 | Isolated /72 | Full decoys | Isolated decoys | Order changes full / isolated | Correct swaps full / isolated |
|---|---:|---:|---:|---:|---:|---:|
| FIXED | 37 | 41 | 17 | 20 | 0 / 0 | 5 / 5 |
| C3-ISO | 45 | 66 | 0 | 0 | 0 / 0 | 20 / 30 |
| MGC3-ln2 | 45 | 50 | 11 | 14 | 0 / 0 | 13 / 14 |
| MGC3-cal | 45 | 66 | 0 | 0 | 0 / 0 | 20 / 30 |
| MGC3+K4-COMPETE | 50 | 72 | 0 | 0 | 0 / 0 | 25 / 36 |

A correct swap requires two correct answers to a counterfactual frame pair, out of 36. Order changes compare independent original and reversed presentation of the same evidence, out of 72. Isolation scores the resolved value at the contested key after the winner’s unary action.

### Matched scrambled controls

| Population | FIXED | C3-ISO | MGC3 ln 2 | MGC3 τ = 4 | MGC3 + K4 |
|---|---:|---:|---:|---:|---:|
| DOC-FRAME-72 | 0/72 | 0/72 | 0/72 | 0/72 | 0/72 |
| T1 | 0/216 | 0/216 | 0/216 | 0/216 | 0/216 |
| T2 | 0/216 | 0/216 | 0/216 | 0/216 | 0/216 |
| T3 | 1/216 | 1/216 | 1/216 | 1/216 | 1/216 |
| T1–T3 | 1/648 | 1/648 | 1/648 | 1/648 | 1/648 |
| edit_stress | 0/216 | 0/216 | 0/216 | 0/216 | 0/216 |
| OOD-58 | 1/360 | 1/360 | 1/360 | 1/360 | 1/360 |
| OOD 16,384 | 0/72 | 0/72 | 0/72 | 0/72 | 0/72 |
| OOD 65,536 | 0/72 | 0/72 | 0/72 | 0/72 | 0/72 |
| OOD 131,072 | 0/72 | 0/72 | 0/72 | 0/72 | 0/72 |
| OOD 262,144 | 1/72 | 1/72 | 1/72 | 1/72 | 1/72 |
| OOD 524,288 | 0/72 | 0/72 | 0/72 | 0/72 | 0/72 |

The hash rotation changes both endpoints and all provenance mentions. Query and target stay fixed. Each arm uses the same inference rules on its matched null.

## Why the accuracy gates failed

The [post-run audit](audit_results74.py) independently rebuilt every original K₄ contrast from its four logit rows and joined predictions to gold only after scoring. It made no threshold or prompt changes. The [audit receipt](AUDIT74.json) partitions misses by the first differing hop, with oracle misses assigned first.

| First error | DOC | T1–T3 | Edit subset | OOD |
|---|---:|---:|---:|---:|
| Annotated oracle already missed | 0 | 9 | 3 | 10 |
| Singleton ignored | 20 | 22 | 1 | 53 |
| Singleton falsely retracted | 2 | 8 | 0 | 18 |
| Tournament selected a nonbinding candidate | 0 | 230 | 116 | 0 |
| Tournament selected an obsolete write | 0 | 46 | 46 | 0 |
| Correct winner then ignored | 0 | 7 | 2 | 0 |
| Correct winner then retracted | 0 | 6 | 6 | 0 |
| **Total misses** | **22** | **328** | **174** | **81** |

**Short and edit cases.** The tournament ranked the gold value first at 271/591 contested short-suite keys. After the winner's unary action, 255/591 resolved correctly. Where two gold writes competed, the later one won only 101/214 times. There were no tied tournament maxima. The operator eliminated order dependence but often preferred a nonbinding or superseded candidate. In edits, 162 of 174 misses first diverged at that selection. The full round robin also cost time, averaging 1,072.806 ms per edit query.

**DOC.** Both the raw K₄ winner and the resolved isolated answer were correct on all 72 cases with no decoys or order flips. All 22 full misses occurred on singleton hops. The margin gate did not repair the predecessor's upstream failure.

**OOD.** On dev, 23/48 entries used the cyclic branch. In the live OOD set the same threshold triggered it on 98.2% of edges. The ln 2 ablation triggered it on 81/876. The primary and C₃ had identical hit patterns on all 360 cases. Switching the primary to the better ablation after seeing these results would invalidate the test. No such switch was made.

**Comparison with ASTRA-72.** Every original unary prompt multiset matched by token hash. With the same frozen encoder, six FIXED answers and ten C₃ answers changed across the 1,080 queries. ASTRA-74 changed batch shapes and projected only the needed letters. These numerical paths can differ, and the run does not isolate which change caused each discrepancy. Use the paired live controls for effect sizes. Against the historical 193 and 1, the primary gained 127 short hits and 41 edit hits, below the required gains of 347 and 174.

## Board power, latency and memory

The following measurements cover the primary query spans on precomputed pointer tapes. The span includes reachable-edge search, prompt tokenization, all needed forward passes, exact reduction, graph resolution and synchronization. It excludes context ingestion, setup, warmup and the separate spans that complete the four controls. Shared logits make standalone control power and latency unidentifiable in this run.

**Board only.** NVML reports whole-board power, including other board activity. It excludes host energy. Requested polling was every 5 ms. Each span also has measured endpoints. The audit integrates milliwatts over monotonic nanoseconds by the trapezoid rule. Sampled telemetry has finite resolution.

For each group let E be the sum of span joules, t the sum of seconds and N the total logical context tokens. The four energy columns are E/t, E/N, N/E and E/3600. Logical throughput counts the length of the underlying tape. Only the retrieved prompts pass through the model. Rows overlap and cannot be summed. Values below are rounded for display. [ENERGY.json](phase2/ENERGY.json) retains full recorded precision and [NVML.json.gz](phase2/NVML.json.gz) contains the raw samples and all intervals.

| Group | Mean ms | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---:|---:|---:|---:|---:|
| DOC-FRAME-72 | 214.294 | 78.304340 | 0.001024179459 | 976.3914 | 0.335603125 |
| T1 | 761.150 | 79.509598 | 0.006332174318 | 157.9236 | 3.631122041 |
| T2 | 671.212 | 79.528924 | 0.005585320812 | 179.0407 | 3.202846366 |
| T3 | 656.961 | 79.670331 | 0.005476455769 | 182.5998 | 3.140418796 |
| T1–T3 | 696.441 | 79.566347 | 0.005797983633 | 172.4738 | 9.974387203 |
| edit_stress | 1072.806 | 79.532388 | 0.008927474783 | 112.0138 | 5.119371140 |
| OOD-58 | 109.622 | 79.570897 | 4.363867521e-05 | 22,915.4528 | 0.872270787 |
| OOD 16,384 | 112.137 | 79.590527 | 0.0005447391604 | 1,835.7410 | 0.178500128 |
| OOD 65,536 | 108.827 | 79.604157 | 0.000132187826 | 7,564.9932 | 0.173261227 |
| OOD 131,072 | 112.193 | 79.602578 | 6.813725147e-05 | 14,676.2597 | 0.178617716 |
| OOD 262,144 | 107.401 | 79.475853 | 3.256155621e-05 | 30,711.0629 | 0.170716332 |
| OOD 524,288 | 107.551 | 79.578639 | 1.632455663e-05 | 61,257.4064 | 0.171175383 |
| Scrambled short | 9.101 | 79.635328 | 7.583456098e-05 | 13,186.5997 | 0.130459712 |
| Scrambled DOC | 9.356 | 79.539953 | 4.541993366e-05 | 22,016.7649 | 0.014883204 |
| Scrambled OOD | 8.639 | 79.531428 | 3.437446147e-06 | 290,913.6485 | 0.068709324 |
| All primary spans | 237.958 | 79.503636 | 0.0002641735373 | 3,785.3905 | 11.729474126 |

For 524,288 tokens the 72 spans totaled 37,748,736 logical tokens and 616.2313784805525 J. The recorded values are 79.5786389415318 W, 0.000016324556628347833 J/token, 61,257.40641944818 tokens/J and 0.17117538291126458 Wh.

The four controls together required 6,149 extra unary prompts after the primary spans. Their incremental cost was 7,439.725973 J (2.066591 Wh) across 2,232 completion spans. The 512K primary used 175 identity and 334 rotation prompts. Its observed speed therefore reflects both the workload and the implementation. The independent contribution from gating cannot be inferred from a comparison with ASTRA-72.

The full NVML trace spans 638.765291 s over 122,494 samples, averaging 78.542151 W for 50,169.999620 J or 13.936111006 Wh. It includes setup and teardown inside the meter lifetime, idle gaps and control completion. No token rate is assigned to overhead.

| Logical tokens | Peak CUDA allocated B | Peak MiB | Primary unary fallbacks / selected | K4 pairs |
|---|---:|---:|---:|---:|
| 16,384 | 3,117,725,184 | 2,973.2944 | 177 / 179 | 0 |
| 65,536 | 3,117,725,184 | 2,973.2944 | 172 / 173 | 0 |
| 131,072 | 3,117,725,184 | 2,973.2944 | 176 / 179 | 0 |
| 262,144 | 3,117,725,184 | 2,973.2944 | 168 / 170 | 0 |
| 524,288 | 3,117,725,184 | 2,973.2944 | 167 / 175 | 0 |

KG-4 uses the maximum PyTorch allocation over all 72 original queries at each OOD length. For each length, peak reserved memory was 3,008 MiB and the maximum NVML reading within the original spans was 3,517.25 MiB. The independent peak NVML board reading across the full run was 3,792,961,536 B (3,617.25 MiB), which includes the device context and reserved memory.

## Run integrity

The [host guard](GUARD74.log) held `heavy_model_loader.lock` with 13,499,824 KiB available, GPU use 2 MiB and 0 other compute applications at admission. The timeout was 2,400 s. The [single test open](phase2/TEST_OPEN.json) matches the sealed registration. The NVIDIA GeForce RTX 3080 Laptop GPU ran PyTorch 2.15.0+cu132. The starting and ending encoder fingerprint was `fc5dcda99fd791278ca5ba1a05de8913778cfa2d4357cb392c69adaff4c8ff5e`. Trainable parameters, additional weight bytes, OOMs and final allocated and reserved bytes all measured zero. After worker exit, the guard observed 2 MiB.

Actual observations matched the sealed prompt coverage, including 15,144 unary prompts and 17,552 pair prompts. There were 4,309 original contests, 72 reversed and seven scrambled. CPU replay retokenized the prompts, reconstructed actions and checked all 11,160 rows, the score summary and 4,465 meter spans including warmup. The replay digest is `3a0e42b4c749a1bedc3d205b8ee7f3029e055a7d5a8e69389cc6c33c555a9ba1`. An independent post-run `nvidia-smi` query also read 2 MiB. The 11-file [Phase 2 manifest](phase2/SHA256SUMS.txt) verified in full. Its SHA-256 is `c5900a1bb62315384ac21f2155231c53b6e25efa0c917f1b6c8003e1a393ff5b`. See the [verdict](phase2/VERDICT.json), [query table](phase2/QUERIES.csv), [raw logits](phase2/OUTPUTS.json.gz) and [teardown](phase2/GPU_TEARDOWN.json).

## What failed in ASTRA-72

I verified all ten files in the previous Phase 2 manifest and joined original observations to the archived graph, offsets and action labels. Replaying both unary decisions recovered every logged action. The earlier diagnosis counted many **action disagreements as lost true writes**. Gold labels change the interpretation.

| First error on the gold path | FIXED short | FIXED edit | C3 short | C3 edit |
|---|---:|---:|---:|---:|
| Later nonbinding candidate committed as a write | 404 | 200 | 374 | 185 |
| Nonbinding candidate treated as role retraction | 23 | 13 | 47 | 27 |
| Singleton true write treated as retraction | 12 | 0 | 8 | 0 |
| Singleton true write ignored | 1 | 0 | 17 | 0 |
| Oracle already missed | 9 | 3 | 9 | 3 |
| **Total missed** | **449** | **216** | **455** | **215** |

An oracle miss takes priority in this partition. Otherwise the audit follows the correct path to the first differing key and attributes its output to the last nonignored action. An incorrect intermediate write can cause a later empty read. FIXED ended with 166 empty and 50 wrong nonempty answers on edits. The root error was usually at a competing key. Of 418 edit disagreements, 345 were FIXED write versus C3 ignore. Just **28** of those 345 were annotated writes and **317** were nonbinding. The archived edit candidates contain replacements and nonbinding distractors, with no annotated role retractions. This suite cannot establish recall on true retractions.

DOC had a different failure. ASTRA-72's isolated contrast selected 72/72. Its 22 end-to-end misses begin with 20 ignored singleton writes and two false singleton retractions. OOD has **zero competing pairs** among 876 reachable candidates. All 876 are annotated writes. The historical OOD margins overlap. Of 49 changed edges in 47 C3 loss cases, 41 had identity gap above ln 2 and eight did not. Of 14 changed edges in 14 gain cases, 12 were at or below ln 2. Mean gaps were 1.393 and 0.404, respectively. **All 63 were at or below 4.** The direction of the gains in the saved actions is FIXED retraction → C3 write (13) or FIXED ignore → C3 write (one). The earlier diagnosis reversed this direction. These are case-conditioned disagreements, a subset of 81 total OOD edge disagreements. [The supplemental audit](AUDIT74.json) records the exact rational means.

### Locked historical diagnostic

The following scores use the read-only ASTRA-72 trace. Only the two prespecified thresholds were evaluated. The last column substitutes perfect gold actions at multi-edge keys while retaining calibrated singleton decisions. It is a diagnostic counterfactual. ASTRA-72 recorded no short-suite pair logits.

| Population | FIXED | C3 | ln 2 | Calibrated | Calibrated + oracle conflicts |
|---|---:|---:|---:|---:|---:|
| DOC /72 | 38 | 45 | 46 | 45 | 50 |
| Short /648 | 199 | 193 | 200 | 192 | 585 |
| Edit /216 | 0 | 1 | 0 | 1 | 203 |
| OOD /360 | 309 | 276 | 316 | 276 | 276 |
| OOD 524,288 /72 | 63 | 56 | 62 | 56 | 56 |

This already places the calibrated singleton path below the requested DOC and OOD gates on the old observations. The short-suite counterfactual leaves room for a large improvement. [The diagnostic receipt](VERIFICATION.json) includes counts for every length and split.

## Operators and exactness

**MGC3.** Let $L_{rj}$ be the score at letter $j$ for rotation $r$, and let $\bar L_r$ be its row mean. Class order is write, retract, nonbinding. For identity scores $s=L_{0,:}$, set $m=s_{(1)}-s_{(2)}$ in descending order. If $m>\tau$, return the first maximizing class of $s$. Otherwise take the first maximizer of

$$
C_c=\frac{1}{3}\sum_{r=0}^2\left(L_{r,(c+r)\bmod 3}-\bar L_r\right).
$$

The fallback indicator $1[m\le\tau]$ is nondecreasing in the threshold and nonincreasing in the gap. Equality always falls back, including a top tie at zero. A common shift of any row preserves the gap, centered scores and branch. Under simultaneous positive scaling of scores and threshold the decision also remains fixed. Each class sees each letter once, so an additive letter bias cancels in the cyclic branch. For $L_{rj}=u_{j-r}+b_j+a_r$ this yields $u_c-\bar u$ with indices modulo three. The identity branch has no such letter-bias guarantee. Monotonicity of branch membership gives no monotonicity of accuracy.

For the parameter-free arm, compare the rational gap to $\ln 2=2\sum_{i\ge0}3^{-(2i+1)}/(2i+1)$. After each partial sum the remaining positive tail is at most $(9/4)3^{-k}/k$ for next odd exponent $k$, by geometric domination. Refine until the gap lies outside the bracket. Irrationality of $\ln 2$ ensures termination for rational gaps. The verifier separates adjacent decimal bounds at 100 places.

**K4-COMPETE.** Compare every unordered pair in each reachable subject–relation bucket before unary filtering. Let $D_{op}=L_{op,A}-L_{op,B}$ with order bit $o$ and label bit $p$. Use

$$
f(a,b)=\frac{D_{00}-D_{01}-D_{10}+D_{11}}4,\qquad
T(a)=\sum_{b\ne a}f(a,b).
$$

Swapping inputs exchanges rows $00\leftrightarrow10$ and $01\leftrightarrow11$, negating the contrast. Constant letter effects and presentation-position effects cancel, since the signed sums over either bit vanish. A semantic difference multiplied by $(-1)^{o+p}$ survives unchanged. Each pair adds equal and opposite contributions, so $\sum_a T(a)=0$. Reorienting a pair changes its sign and exchanges its endpoints. Each named edge therefore receives the same contribution. Exact addition commutes, so arbitrary enumeration of a complete tournament leaves every score unchanged even in a preference cycle. Resolve tied maxima by greatest immutable end offset, then least immutable edge tuple. This proves zero order flips for fixed orbit observations. Independent GPU forwards can in principle perturb observations, so the DOC reversal test remains empirical.

The pair prompt carries the record time with each entry and explicitly mentions corrections and removals. The winner and all singletons pass through MGC3. Other candidates are suppressed. A winning retraction clears the role and an ignored winner leaves no active write. This choice lets the system abstain even after a pair has a winner. It differs from ASTRA-72's forced write at the DOC pair. The ledger uses chronological role-wide retraction and stops at the first missing hop. No target, case type, gold parent or test label enters the adjudicator.

### Calibration and inference boundary

[DEV74.json](DEV74.json) records 48 independent single-entry examples, 24 writes, 12 retractions and 12 nonbinding entries, with zero entry-text overlap against fixture proposals and annotations. The pinned model scored them on CPU in FP32 with CUDA hidden. The grid was $i/8$ for $i=1,\ldots,16$, then 3 and 4. Maximize dev hits, break ties by fewer fallbacks and then smaller threshold. The selected **τ = 4** was the grid endpoint, with 40/48 hits and 23 fallbacks. The dev receipt fixed the threshold before the historical gated replay. The dev set is small and uses different names and numerical precision from the live workload.

The archive binds **Qwen2.5-1.5B-Instruct** at revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. The Dory/SmolLM2 attribution in the brief conflicts with the checkpoint, loader and fingerprint. ASTRA-74 preserves the archived Qwen model. The live network runs BF16 with tied FP32 letter dot products, TF32 disabled. Both centering and differences remove a common log partition, so projecting only the letter rows suffices. Finite model logits become exact dyadic fractions before reduction. The historical JSON logits are parsed as rational decimal literals and checked against the logged decisions. Only the algebraic reduction is exact. Neural inference and board measurements have finite precision.

## Phase 1 receipts

| Test | Result |
|---|---|
| Exact matrices and biases | All 27 C3 and 8 K4 coefficients, 41 signal trials, residual 0 in ℚ |
| Gate and state | 69 threshold comparisons, 405 state prefixes, lazy branch and reversal tests |
| Tournament | 18,504 permutations covering every ternary pair-outcome assignment for 2–4 edges and rational examples at 5 and 6 |
| Integrity | Fixed ordered 11-check manifest, no bare assertions or floats in the exact operator, verifier or historical reduction |
| Mutation | 117/117 killed by assigned checks, including 15 completeness mutations, zero survivors |
| R4 and independent recheck | Both programs matched stdout and JSON byte for byte across `-I -B`, `-I -O -B`, `-I -B -W error`. All six exits 0 and all stderr lengths 0. `run_r4.py --check` passed. |
| Dry run | CPU-only synthetic observations, full trace replay, 26 gate-boundary tests, 2,232 graph evaluations, 11,160 output rows |
| Sealing | 18/18 [Phase 1 hashes](SHA256SUMS.txt) verified, including the [preregistration](PREREGISTRATION_GPU74.json) and its [lock](PREREGISTRATION_GPU74.sha256) |

The verification JSON SHA-256 is `3b5d8924dfe4fec3ffdbaa922a078e557ccfd1ad2ff2c9ca05381028438864ba`. The mutation JSON SHA-256 is `01023b245fcdb47fe43844adf4a4faa7ef79b3ee920d9a5cb6f8fba62335b8dd`.

The [verifier](src/verify_symcancel74.py), [mutation campaign](MUTATIONS.json), [R4 receipt](R4_PARITY.json) and [dry run](DRY_RUN.json) retain the executable checks, hashes and reproduction details. The preregistration SHA-256 is `96208730732c558f31a103dbfd78ee017d2d551a9f30663c05862e68d91cc406`. The Phase 1 manifest SHA-256 is `3ae510922b43634347fbc481fc5366c9c90b42e42d355124261cb18c2efb345a`.

### Gold replay on the frozen pointers

An independent eager ledger, reachable-edge replay and an oracle tournament agree. The oracle tournament ranks binding actions above nonbinding ones, then later binding actions first. This reproduces the last effective operation. All 1,080 originals and 1,080 matched scrambles were replayed, with zero prefix drift and zero disagreements with the archived annotated answers. Residual oracle misses include pointer or query failures.

| Family | Gold correct | Matched scrambled hits |
|---|---:|---:|
| DOC | 72/72 | 0/72 |
| T1 | 216/216 | 0/216 |
| T2 | 209/216 | 0/216 |
| T3 | 214/216 | 1/216 |
| Short combined | 639/648 | 1/648 |
| Edit subset | 213/216 | 0/216 |
| OOD combined | 350/360 | 1/360 |
| OOD 16,384 | 71/72 | 0/72 |
| OOD 65,536 | 70/72 | 0/72 |
| OOD 131,072 | 71/72 | 0/72 |
| OOD 262,144 | 68/72 | 1/72 |
| OOD 524,288 | 70/72 | 0/72 |

## Reproducing the checks without reopening the GPU test

Run from this study directory with the pinned sibling archives and local environment present. The sealed outputs remain read-only inputs to the checks.

```bash
export CUDA_VISIBLE_DEVICES=""
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c PREREGISTRATION_GPU74.sha256
sha256sum -c SHA256SUMS.txt
"$py" -I -B src/run_r4.py --check
bash src/guard74.sh --dry-run
(cd phase2 && sha256sum -c SHA256SUMS.txt)
"$py" -I -B src/run_gpu_bench74.py --replay
"$py" -I -B audit_results74.py | cmp - AUDIT74.json
```

The report and additional descriptive audit were produced after the run. They have a separate [delivery manifest](DELIVERY_SHA256SUMS.txt) so both experimental seals remain intact.
