# ASTRA-76 | Semantic calibration, context subtraction and deterministic replay

**Preregistered verdict — FAIL.** The 30-parameter primary passed KG-1 and failed KG-2, KG-3 and KG-4 in one guarded RTX 3080 Laptop GPU run. Context subtraction improved both DOC and OOD over the matched six-feature fit. The improvement left a large loss of genuine writes. In DOC, the primary resolved the competing choice correctly in **72/72** trials, yet answered only **20/72** complete queries correctly. All 52 failures dropped a required, uncontested write elsewhere in the chain.

[Sealed plan](PREREGISTRATION_GPU76.json) · [Verdict](phase2/VERDICT.json) · [Full tables](ASTRA76_TABLES.md) · [All scored rows](phase2/QUERIES.csv) · [Error audit](AUDIT76.json) · [Independent checks](CROSSCHECK76.json) · [Delivery hashes](DELIVERY_SHA256SUMS.txt)

## Kill gates

| Gate | Result | Evidence for the sole primary |
|---|---|---|
| KG-1 | PASS | 9 inputs, 30 FP32 scalars, 120 bytes. Frozen model hashes unchanged, no trainable backbone parameters. Zero overlap in 13 populations, zero replay residual, 106/106 assigned mutation kills, three byte-identical R4 modes and zero bare assertions. |
| KG-2 | FAIL | DOC 20/72 against ≥64. Zero decoy answers and two order flips, both within the limit of two. Edits 67/216 against ≥180. |
| KG-3 | FAIL | Short 234/648 against ≥540. OOD 93/360 against ≥324. OOD at 512K 17/72 against ≥65. |
| KG-4 | FAIL | 310.044 ms at 512K against <150 ms and 742.054 ms on edits against <200 ms. Peak allocation 3,139.107 MiB against ≤3,300, OOD range 0 B. Scrambled hits 0/648 short and 1/360 OOD. Live board telemetry and cleanup passed. |

## Matched answers

| Population | Full primary | No delta | MGC3(ln 2) | FIXED | Full-only wins / losses against no delta |
|---|---:|---:|---:|---:|---:|
| DOC-FRAME-72 | 20/72 | 8/72 | 45/72 | 38/72 | 12 / 0 |
| T1–T3 | 234/648 | 173/648 | 200/648 | 199/648 | 73 / 12 |
| Edit stress | 67/216 | 54/216 | 0/216 | 0/216 | 22 / 9 |
| OOD-58 | 93/360 | 53/360 | 316/360 | 307/360 | 43 / 3 |
| OOD-512K | 17/72 | 12/72 | 62/72 | 63/72 | 6 / 1 |

The preregistered secondary comparison for joint improvement over no delta passed by **+12 DOC** and **+40 OOD**. Both calibrated arms got the isolated DOC key right 72/72 times and followed all 36 isolated framing swaps. The full model improved the other required writes, raising the count of completely correct swap pairs from 4 to 10. The paired comparison includes refitting and separate synthetic selection of λ. It cannot identify the effect of subtraction with every other coefficient held fixed.

The historical ASTRA-75 raw-state head achieved 60 DOC, 445 short, 149 edit, 64 OOD and 17 OOD-512K answers. Relative to those counts the primary lost 40, 211 and 82 on the first three, gained 29 on OOD, and tied at 512K. The synthetic extension and prompt changes also differ between studies. The low parameter count alone did not establish genre invariance.

### Which edges failed

On T1–T3, the primary rejected **1,407/1,600** nonbinding candidates and retained **1,318/1,821** genuine writes. Live MGC3 rejected 46/1,600 and retained 1,759/1,821. On edits, the primary rejected 710/801 nonbinding edges and retained 550/752 writes. The largest edit failure bucket was a nonbinding candidate that influenced the final state, accounting for 74 of 149 misses.

All 876 reachable original OOD edges were genuine writes. The primary accepted **488 (55.7%)**, called 384 nonbinding and retracted four. Its 267 OOD misses break down into 255 ignored singletons, two retracted singletons and ten queries that already failed with annotated actions. There were no competing OOD keys. Sorting cannot recover a missing write. Across lengths the primary scored 22, 17, 16, 21 and 17 out of 72.

| Genuine OOD writes retained | Primary | No delta | MGC3 | FIXED |
|---|---:|---:|---:|---:|
| Logbook listing | 154/329 | 118/329 | 318/329 | 316/329 |
| Consular log | 132/262 | 97/262 | 259/262 | 260/262 |
| Notary certification | 202/285 | 139/285 | 264/285 | 256/285 |
| Logbook listing with “friend” | 32/115 | 25/115 | 110/115 | 110/115 |
| All | 488/876 | 354/876 | 841/876 | 832/876 |

Subtraction cancels an identical additive term in the two contrasts. It does not force the frozen model to decompose its logits that way. In a [post-run check](GENRE76.json) of these true writes, the range of the three genre means for the assertion channel went from 2.147 contextual logit units to 2.351 after subtraction. For nonbinding it went from 2.205 to 2.620, and for revocation it fell from 2.464 to 1.656. These descriptive ranges include differences in contexts and role mix. The delta channels still vary across genres, and the calibrated head also uses the contextual channels directly.

### Seven-bucket audit

The [audit](AUDIT76.json) partitions all 2,634 original misses across four arms, checking the annotated replay first, then the first differing hop. Each missed query contributes once per arm. The edit column is a subset of short. The [appendix](ASTRA76_TABLES.md) includes all four arms, every length and every short suite.

| First failure, primary | DOC | Short | Edit | OOD | 512K |
|---|---:|---:|---:|---:|---:|
| Annotated replay already misses | 0 | 9 | 3 | 10 | 2 |
| Singleton ignored | 52 | 154 | 16 | 255 | 52 |
| Singleton retracted | 0 | 0 | 0 | 2 | 1 |
| Contest affected by nonbinding entry | 0 | 162 | 74 | 0 | 0 |
| Contest retains obsolete write | 0 | 17 | 17 | 0 | 0 |
| Correct contested write ignored | 0 | 59 | 26 | 0 | 0 |
| Correct contested write retracted | 0 | 13 | 13 | 0 | 0 |
| Total misses | 52 | 414 | 149 | 267 | 55 |

### Replay and control fidelity

[CPU replay](phase2/VERDICT.json) rebuilt the features from saved logits, regenerated the prompt hashes, reproduced both FP32 heads and validation grids, and matched the score CSV, schedule and summary. An [independent CPU check](CROSSCHECK76.json) used the ASTRA-74 per-key ledger and cyclic algebra. It verified the 8,928 new rows and the 6,696 historical rows. All 10,096 calibrated decisions agreed with an independent FP64 dot product. All 1,397 context-free edge observations had exactly zero deltas.

The live controls implement the historical prompt and decision rules. Their forward observations differ from the historical run. All 5,048 identity prompt hashes and 980 historical rotation prompt hashes matched, but every identity logit vector differed numerically. The new batching combines all prompts for each edge and uses a five-token projection. Across 2,232 variants, FIXED changed 35 actions and 13 answers relative to ASTRA-75. MGC3 changed 47 actions and 11 answers. Its live OOD total is 316/360, one below the historical 317/360. All comparisons in the matched tables use this run's observations.

[Order diagnostics](ORDER76.json) traced both primary answer flips to seed 24043, trials 2 and 3, offset 2889. Reversal moved an identical input from a batch of 27 prompts to a batch of nine. The observed write-minus-nonbinding margin changed from +0.083 to −0.181. Both answers became NONE. This locates the change upstream of integer replay. The ledger had zero drift wherever the action labels stayed fixed. The two end-to-end flips count against the gate.

## Runtime and energy

The [host guard](GUARD76.log) acquired its lock, verified at least 10 GiB available RAM and an idle GPU, and returned zero. One offline worker initialized CUDA device 0 before resetting peak counters. The [teardown receipt](phase2/GPU_TEARDOWN.json) records zero OOMs, zero allocated and reserved bytes after cleanup, and 2 MiB board usage after worker exit. The global allocated peak and all five OOD peaks were **3,291,592,192 B**. NVML observed a higher whole-board peak of 3,677.25 MiB. The gate applies to allocated PyTorch memory.

Latency covers reachability, tokenization, all primary forwards, calibration, replay and synchronization on precomputed tapes. It excludes tape construction, synthetic extraction and the extra CPU work to score the three comparison arms. At 512K the model processed 1,575 short prompts for 175 edges in 87 batches across 72 queries. The logical tape length is the energy denominator. The historical ASTRA-74 edit mean of 1,072.806 ms divided by 742.054 ms gives **1.45×** across runs, below the desired 5×. The 95.434 ms ASTRA-75 figure was its edit mean. Its 512K mean was 38.301 ms.

| Measured group | Mean ms | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---:|---:|---:|---:|---:|
| 512K originals | 310.044 | 79.6476 | 0.0000471006 | 21,231.15 | 0.493886 |
| Edit originals | 742.054 | 79.5905 | 0.00617960 | 161.82 | 3.543628 |
| All 2,232 primary spans | 258.861 | 79.4151 | 0.000287060 | 3,483.59 | 12.745656 |

**Board only.** [NVML](phase2/NVML.json.gz) measures the entire GPU board, including other board activity, and excludes the host. Over the full 760.614 s meter lifetime, including setup, synthetic processing and teardown, [energy](phase2/ENERGY.json) totaled **58,054.637 J (16.126288 Wh)** at 76.326 W. Group rows overlap. Shared observations prevent standalone control timings.

The 5 ms poll request produced 138,396 trace samples with a 5.252 ms median gap and a 10.352 ms 99th percentile. The 1.331 s longest gap intersected no metered span. Twelve original and 773 scrambled intervals had only the two measured endpoints. Trapezoidal integration reproduced all 2,233 meter intervals exactly under the recorded arithmetic. A separate exact rational calculation rounded once to binary64 differed by one unit in the last place (1.82 × 10⁻¹² J) for the synthetic span alone. All evaluation intervals and the whole trace agreed exactly. Sample cadence limits physical precision.

## Evidence and verification

The model file SHA-256 was `dd924a11b4c220f385b51ffa522daea7c9f3d850e31b162bb5661df483c6d3ee` before and after. Both in-memory fingerprints were `fc5dcda99fd791278ca5ba1a05de8913778cfa2d4357cb392c69adaff4c8ff5e`. The [verification receipt](VERIFICATION.json) includes 4,155 state trials and 4,320 prefix and full-tape comparisons. The [mutation suite](MUTATIONS.json) compiles edits in memory and recorded zero survivors or misattributions. [R4](R4_PARITY.json) matched stdout and JSON in all three isolated modes. The [CPU rehearsal](DRY_RUN.json) used simulated scores and exercised 28 gate boundaries. The [run manifest](phase2/SHA256SUMS.txt) covers the recorded results, including [answer logits](phase2/OUTPUTS.json.gz) and [synthetic logits](phase2/SYNTHETIC_LOGITS.json.gz).

## What was fixed before scoring

The [preregistration](PREREGISTRATION_GPU76.json) has SHA-256 `a3f975780911b07a2b52cd08939831f8a1fd3e4d5d383aa8868f441a2497dcdb`. Only the full model decides the verdict. Neither control, the matched ablation, nor any post-run diagnostic can replace it. All four arms use the same observed logits.

**Population accounting.** The pinned tapes contain 1,080 originals, 1,080 scrambled counterparts and 72 separately evaluated DOC presentation reversals. That makes 2,232 variants. The 6,696 rows in ASTRA-75 cover three arms. ASTRA-76 preserves all variants and adds an arm, giving 8,928 rows. The 216 edits are part of the 648 short trials. The five OOD groups of 72 are part of the 360 OOD trials. The seeds are 24017, 24043 and 24089.

**Data separation.** [SYNTHETIC75](SYNTHETIC75.json) is the byte-identical original. [SYNTHETIC76](SYNTHETIC76.json) preserves each original split as its prefix and adds 240 training and 60 validation records. The extension includes terse directory entries, paired authoritative and draft contexts, rescissions and disputed entries. The first lexical check rejected four proposed role words and two template families. Those proposals were replaced before fitting. The final [disjointness audit](DISJOINTNESS_AUDIT.json) reports zero conflicts in all 13 populations, including DEV74 and scrambled controls. It checks entities, values, relations, masked templates, word and masked four-grams, Qwen BPE four-grams and reciprocal slot-in-vocabulary checks. Shared inference instructions are outside the record audit.

| Split | Write, bare / framed | Retract, bare / framed | Nonbinding, bare / framed | Total |
|---|---:|---:|---:|---:|
| Train | 90 / 365 | 42 / 98 | 65 / 300 | 960 |
| Validation | 32 / 67 | 9 / 22 | 10 / 70 | 210 |

CPU preflight inspected the tapes for lexical rejection, deterministic oracle checks and a hash-based mock rehearsal. The fit used only synthetic records and their frozen-model logits. No benchmark scores determined the prompts, hyperparameters or model selection. Both weight files and [FIT.json](phase2/FIT.json) were written before [TEST_OPEN.json](phase2/TEST_OPEN.json). The recorded timestamps differ by 3,832,410 ns. The opening receipt pins the fit file.

### Frozen semantic features

The fixed revision of Qwen2.5-1.5B-Instruct is `989aa7980e4cf806f80c7fef2b1adb7bc71aa306`. The model uses BF16 and causal SDPA. Projection after the final RMS normalization uses the tied LM output weights in FP32 with TF32 disabled. The answer tokens A, B, C, Yes and No have IDs 32, 33, 34, 9454 and 2753. The learned heads see only answer-logit contrasts. There is no hidden-state probe.

1. For the first three features, classify each entry using all three cyclic permutations of the archived options. Subtract each row mean, map letters back to semantic classes, average as exact rationals over the observed FP32 numbers, then round to FP32. The FIXED control uses the identity row. MGC3 uses the cyclic result only when the identity top-two gap is at most ln 2, tested with rational bounds.
2. For the next three features, ask whether the claim is current, whether it is disputed or nonbinding, and whether a prior assignment was revoked. Each contrast is the Yes logit minus the No logit. The log normalizer cancels. Each query states the parsed subject, role and value.
3. For the remaining three features, repeat the same binary prompts with context replaced by a dash, leaving the entry and claim unchanged. Subtract the isolated contrast from the contextual contrast in FP32. A preceding proposal counts as a separate observation under the archived masking rule. Missing or masked context yields three exact zeros and needs no duplicate prompts.

All six or nine prompts for an edge share one batch, with up to three edges per batch and right padding to 120 tokens. No logits are reused between queries. The full schedule includes 5,048 edge observations, 3,651 with context, 41,241 evaluation prompts, 3,239,767 unpadded prompt tokens and 2,208 evaluation batches. There were no pairwise model calls.

### Fit and replay

For each head, minimize summed multinomial negative log-likelihood plus λ/2 times the squared Frobenius norm of the slopes. Intercepts are unpenalized. The deterministic FP64 Newton solve uses the analytic Hessian and a two-coordinate orthonormal basis for the zero-sum class plane. It starts from zero and requires a maximum absolute full gradient below 10⁻⁷ before export. Both heads store three complete FP32 rows with an intercept. The ablation removes only the three delta inputs and repeats the same fitting and selection procedure.

| Head | Shape | Scalars | Payload | Selected λ | Validation NLL | Validation hits |
|---|---:|---:|---:|---:|---:|---:|
| [Primary](phase2/W_cal.npy) | 3 × 10 | 30 | 120 B | 10 | 0.585396 | 175/210 |
| [No delta](phase2/W_no_delta.npy) | 3 × 7 | 21 | 84 B | 100 | 0.596465 | 166/210 |

Each head is an independent arm. The two controls have no learned parameters. The selection criterion was lowest validation NLL over λ in {0.01, 0.1, 1, 10, 100, 1000}, preferring larger λ on a tie. There was no validation refit. Scores use the first argmax in write, retract, nonbinding order.

The breadth-first search collects at most 24 distinct reachable candidates. DET-ORDER sorts by positive integer end offset with the archived canonical tie break. A write replaces the subject-role value, a retraction clears the key even if its operand differs, and a nonbinding record leaves the key unchanged. A missing key stops the route walk. OOD hits additionally require a valid parsed query.

### Reproduce the CPU checks

Run from the study directory. The GPU entry point rejects a second opening. These commands only verify saved artifacts and rebuild CPU diagnostics. They require the pinned sibling archives and the offline environment.

```bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c DELIVERY_SHA256SUMS.txt
sha256sum -c SHA256SUMS.txt
(cd phase2 && sha256sum -c SHA256SUMS.txt)
"$py" -I -B src/run_r4.py --check
src/guard76.sh --dry-run
"$py" -I -B src/run_gpu76.py --replay
"$py" -I -B src/audit76.py | cmp - AUDIT76.json
./postrun76.sh | cmp - CROSSCHECK76.json
./order76.sh | cmp - ORDER76.json
./genre76.sh | cmp - GENRE76.json
./tables76.sh | cmp - ASTRA76_TABLES.md
```
