# Audit receipt AH

Independent audit of the CPU triad for bayt-al-hikma#43, weft-loom#104, and kernels#103. Raw T0 read: bayt issue body, weft issue body, kernels#103 comment, kernels#103 full thread. Protocol gates from the LPI-494 Track 2 section were applied to the files on disk.

Sealed after a clean rerun. Pre-run and post-run file digests matched.

## Promotion verdicts

| Repo | Verdict | Why |
| --- | --- | --- |
| bayt-al-hikma#43 | HOLD | Fixture and loss table reproduce. Worlds, sentences, and Swahili surfaces are isolated. `test_unseen_worlds` still reuses all 21 train template families. |
| weft-loom#104 | DO_NOT_PROMOTE | Arm B fails quotation and wordplay. Arm D recovers them on a glyph rule. Holm on five identical seeds is 0.15625. Scored fixture is not the bayt fixture. |
| kernels#103 | DO_NOT_PROMOTE | Stage bills are present and the oracle is off the frontier. Correction parse still writes the subject as the token `correction`. Swahili retrieval control is 15/15. Holm stays shut. |

No universal-invariant claim and no language-superiority claim appears in the loss report or the Pareto report. Both texts refuse those claims.

There is no single shared fixture.

| Fixture | Records | SHA256 |
| --- | --- | --- |
| `bayt43_benchmark/fixtures/bayt43_items.jsonl` | 13100 | `e815c57cc928b12a6dfefe18fcccdbd8a028f3bb10819c561ea9207bb00625dc` |
| `shared/triad_fixture.jsonl` | 1797 | `d96f2dbaf201b0062b826008cea4565c6c1b2a8db265a675a6e2c98648b8a597` |
| `kernels103_cost/cpu_fixture.jsonl` | 220 | `b7c8fc1fb87add115a2748f78681c5cecddc1383731d0090fdf7155e109c2c49` |

Bayt schema is `bayt43.item.v1`. Weft reuses that schema name on its own generator. Kernels schema is `triad-ah-fixture-v1`. The Pareto report scores the kernels fixture only.

## Zero gold leakage

Deployable predict paths do not read `diagnostic_gold_C`, `diagnostic_gold_R`, or `gold_answer`.

Weft `arm_view` for arms A1, A2, B, C, D, E, F, and Ctrl-1 through Ctrl-5 copies only `lang`, `query_text`, `register`, `seq_len_tokens`, `surface_text`, and `target_lang`. Ctrl-6 adds `diagnostic_gold_C` and is tagged diagnostic ceiling. A live mutation on a fitted seed-101 model replaced `gold_answer`, `diagnostic_gold_C`, and `diagnostic_gold_R` on a held-out quotation row and a held-out negation row. Deployable answers stayed identical. The quotation gold was `nahr`. Arm B stayed `UNCERTAIN`. Arms A1, D, and E stayed `nahr`. The oracle negation answer moved from `NO` to `UNCERTAIN` when C was replaced, so the ceiling does read C. The oracle quotation answer stayed `UNCERTAIN`, which matches a C record that has no quoted string. `self.w` is absent from `predict`. The SGD buffer does not affect answers. `fit` does read `gold_answer` on `train_worlds` rows. That is train supervision. Swahili rows are rejected inside `fit`.

Kernels `arm_view` omits `gold_answer`, `diagnostic_gold_R`, `requires_residual`, `ambiguity_flag`, `pair_perturbation_type`, and `task_family`. Ctrl-6 is the only caller that copies `diagnostic_gold_C`. A direct call on `Ali holds 3 books . correction Ali holds 9 books .` with gold answer `9` returned `3` from A1, B, and D, and `9` from Ctrl-6. The deployable answer is the parsed state. The ceiling answer is the gold event list.

The weft byte ledger, after prediction, sizes some residual spans from `diagnostic_gold_R`. That touch is in the accountant, and it does not enter `predict`.

## Splits and contamination

Sentence strings do not cross train, val, and test on any of the three files. Swahili rows sit only in `test_unseen_lang_sw`: bayt 2620, weft 77, kernels 15.

Bayt counts: `train_worlds` 5112 on 15 worlds, `val_worlds` 1704 on 5 worlds, `test_unseen_worlds` 1704 on 5 worlds, `test_heldout_family` 1960, `test_unseen_lang_sw` 2620. Train world ids are disjoint from `test_unseen_worlds` and from `val_worlds`. The five held-out families (`ent_scope`, `hop_d4`, `fail_pun`, `contra_embedded`, `synth_cycle`) do not appear in `train_worlds`. `test_unseen_worlds` reuses all 21 train template families. Swahili rows reuse 15 train world ids with new surfaces. Both presentation orders `binding_first` and `nonbinding_first` are present. Uncertain gold count is 1500. Task families are the six required families. Perturbations include possessive negation, embedded possessive negation, causative form, scope, evidentiality, noun class, quotation, and wordplay.

Weft counts: train 852 on 6 worlds, val 304 on 2, `test_unseen_worlds` 548 on 4, `test_heldout_family` 16 on 1 family, Swahili 77. Unseen-world ids are disjoint from train. Those worlds reuse all 18 train template families. The family holdout is 16 rows. Swahili world ids overlap 3 train worlds.

Kernels has no train split. All 220 rows are test rows (205 seen-language, 15 Swahili). The deployable parser is a hand lexicon written to that grammar. The report states this is an upper bound under a perfect train-language lexicon.

`sha256sum -c fixtures/SHA256SUMS.txt` from `bayt43_benchmark` passed 5/5 before and after the rerun.

## Failure controls and what recovery costs

Bayt loss report `1182ed8f258857a1b74ec4b8f84fa341afe136bd9058c471734b15c60a9bb89c`, recomputed by the measure script. On 1000 quotation and wordplay rows, invariant-only decoder loss is 1000000/1000000 and residual-retaining decoder loss is 0. Concept-graph false-merge on those couples is 1000000/1000000. On the other different-gold couples the concept-graph false-merge is 0 (`concept_graph_on_c_distinguished` 0/5750). H5 is that C-distinguished merge count. Paraphrase content Jaccard, in millionths: raw 364201, rasm 529062, stem 724063, root 1000000. Smoothed lift, in millionths: raw 12064773, root 1975442. Root false-merge exceeds raw on negation, role swap, evidentiality, and binding. Lossy signed-sum false-merge is 500/500. Reversible state false-merge is 0/500. H1 through H6 printed true on the rerun.

Weft, eval on its own fixture, five seeds, standard deviation 0.000000. Arm B quotation accuracy 0 and wordplay accuracy 0. Arm A1, Arm D, and Arm E are 1 on both. Arm D fetch rate on non-residual items is 0. The gate is the presence of a quote glyph or a tilde in the query, separate from the margin head. Amortized FLOPs per correct answer: D 692951, E 1679489, A1 1706464, B 754802. The D point gap versus A1 is 1013513. One-sided sign p on five identical signs is 0.03125. Holm across A1, A2, Ctrl-1, Ctrl-3, and F is 0.15625. P1 true, P2 true, P3 false. Verdict in the file is `DO_NOT_PROMOTE`. Swahili split accuracy: B 0, A1 and D 0.142857, oracle 0.857143. Noun-class accuracy is 0 on every deployable arm and 1 on the oracle. Held-out family accuracy is 0 on every deployable arm and 1 on the oracle. Fixed fusion accuracy equals B (0.804992). Arm F is 0.449298.

The weft field `narrow_8bit_negation_erasure_en` is 4/8. The code scores `gold_answer == "YES"` on eight English negation rows. It does not delete a negation token and re-parse. That 4/8 figure is a label base rate.

Kernels Pareto, 220 items, same numbers in `pareto_receipt.json` and `TRIAD_PARETO_REPORT.md`. Quote correct out of 5: B 0, C 0, F 0, Ctrl-6 0, A1 5, D 5, E 5. Wordplay correct out of 10: B 0, D 10, E 10, Ctrl-6 0. Family correction: B 5/10, D 5/10, Ctrl-6 10/10. The reproduced parse of the correction sentence stores the second books event under subject `correction`, so Ali stays at 3. Ctrl-4 on `unseen_sw` is 15/15. B and D on that row are 0/15. The Swahili slice has no negation or role-swap pair, so surface retrieval can clear it. Bottleneck probe that strips negation tokens and re-parses: 0/3. Single threshold on scores 1/4, 1/2, 3/4 admits the desired set: 0. Decoupled gate: 1. Lossy pool keeps the negative sign: 0. Reversible state keeps both signs: 1. Batch mismatch on the negation sample: 0. P1 is 1, P2 is 1 (recover flag 1, fetch 465 basis points on non-quotation items), P3 Holm pass is 0. File verdict `DO_NOT_PROMOTE`. Ctrl-6 is excluded from the frontier.

## End-to-end cost

Kernels stage sums are present for encode, core, residual, and decode, and they add to the cold end-to-end bill. `train_flops` is a separate column (10600 on the main arms, 0 on Ctrl-6). Example cold sums: A1 encode 349184, core 124658688, residual 0, decode 3520, total 125011392. D encode 13922944, core 113248, residual 478744, decode 3520, total 14518456. Bytes are reported for input, concept, residual, and output. RAPL status is `UNREADABLE`. Energy is the FLOP bill per correct answer. Accounted wall is `e2e_flops / 64` microseconds. Host `perf_counter` and the tracemalloc peak are sampled and left out of the published bytes so the three interpreter modes stay identical. Peak bytes in the table are accounted input, concept, residual, output, and activation. Cold crossover where B undercuts A1 is L=128. Amortized crossover is L=32.

Weft uses the same disclosure. Energy source string is `FLOP_PROXY_RAPL_UNREADABLE`. Wall is amortized FLOPs divided by 2000000. Peak bytes are analytical. `train_align_flops` is carried beside inference cost. These are labeled formula bills.

Matched-accuracy note on the kernels grid: among deployable arms within 2 percentage points of the best deployable accuracy, the report names D. Unconstrained FLOPs per correct answer also favor cheap low-accuracy arms. That column is not the promotion test. Descriptive cost dominance of D does not clear Holm.

## R4 three-mode parity

AST assert count is 0 in all four scripts. Each script was run as `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`. Every mode exited 0. Stderr was empty. The three stdout SHA256 values matched inside each script.

| Script | Stdout SHA256 | Seconds (the three modes) |
| --- | --- | --- |
| `bayt43_benchmark/build_shared_benchmark.py` | `106f3aa939c99fe6145f49b2bee27a30af86523e31a334e3a12788e1f9d41582` | 2.032, 2.027, 2.056 |
| `bayt43_benchmark/measure_lexical_vs_semantic_loss.py` | `82d34366ee2c9b8cf27a832792afdafa69ecb26ef700e426ed70e8b4afbb39ae` | 2.703, 2.726, 2.254 |
| `weft104_arms/run_weft104_experiment.py` | `e1d902c9c8b6cb824e30548c39b45f8e0d6165c6cbd2d6bbcb4e9f2e36a5d80b` | 4.220, 4.072, 3.719 |
| `kernels103_cost/e2e_cost_profiler.py` | `cf301e167ce00b720a60a89fcbc7c0726ea18b36c50117274e467ed51c637454` | 1.297, 1.256, 1.314 |

The kernels stdout digest equals the on-disk report digest.

Shipped tree scan, briefs and swarm state excluded: 0 em dashes, 0 en dashes, 0 UUIDs. JSON, JSONL, and the Pareto report contain no host-home prefix. The four Python sources contain a guard that searches for that prefix and rejects it. Outputs of the four runs contain no host-home prefix. Ten-digit tokens in the weft results are FLOP totals. Ten-digit tokens in the sources are the LCG multiplier `1103515245`, the FNV offset `2166136261`, and `2147483647`. No tracker id turned up.

## File SHA256

| Path | SHA256 |
| --- | --- |
| `bayt43_benchmark/build_shared_benchmark.py` | `44953e869c17af665d59cbff4cb068b0555c695ac4ec1a004daecbeec21583f4` |
| `bayt43_benchmark/measure_lexical_vs_semantic_loss.py` | `57fe9b2204a2747003a78b53c9fb392b1b9b385fb11b3960a6bafe0e3e38120e` |
| `bayt43_benchmark/fixtures/bayt43_items.jsonl` | `e815c57cc928b12a6dfefe18fcccdbd8a028f3bb10819c561ea9207bb00625dc` |
| `bayt43_benchmark/fixtures/bayt43_schema.json` | `cc0880f3089b8ed86d5be9df888e3162145cae1047c0cf3bdf2364de3f0a478d` |
| `bayt43_benchmark/fixtures/bayt43_preregistration.json` | `18a624d0b5b5bc1d30aadc80af61caa3c6d027edf7ad7adb7ece530fd7a57fb5` |
| `bayt43_benchmark/fixtures/bayt43_lexicon.json` | `12cbb88807ceff9a1bad99850bf645fbae398ad95eecde7a6bf2bf39fd28e733` |
| `bayt43_benchmark/fixtures/bayt43_provenance.json` | `82d4d6eb7bc7b1d4bd52def3a6d2b07e45be2d1ca6a5dfa8a6ae043a46763951` |
| `bayt43_benchmark/fixtures/SHA256SUMS.txt` | `3553c7c355f37807ddc9b081db4388c5a3bc0b05f7638b65a4cfb6da10a2d94f` |
| `bayt43_benchmark/fixtures/bayt43_loss_report.json` | `1182ed8f258857a1b74ec4b8f84fa341afe136bd9058c471734b15c60a9bb89c` |
| `shared/triad_fixture.jsonl` | `d96f2dbaf201b0062b826008cea4565c6c1b2a8db265a675a6e2c98648b8a597` |
| `shared/triad_schema.json` | `4e5165b9c531e692795ea5111e58ecc2737207a1cabc4e378441caa886c6dbef` |
| `weft104_arms/run_weft104_experiment.py` | `f880f201cee1895df008709ee3df743e8bbcd36ce839ac6d2164e480d35db910` |
| `weft104_arms/weft104_results.json` | `edb723bdf027e9fd618302e5f21219b608809cc143d9a0c5ac8b15541d7c7db0` |
| `kernels103_cost/e2e_cost_profiler.py` | `3d18a0f5065387afd93b6847cee2baec55eacf4a9d9db319f4b190c7b838a21a` |
| `kernels103_cost/cpu_fixture.jsonl` | `b7c8fc1fb87add115a2748f78681c5cecddc1383731d0090fdf7155e109c2c49` |
| `kernels103_cost/pareto_receipt.json` | `4173e6b58a000b659b5dad065e0e37db1198d91505580c422c2000f3265e4999` |
| `TRIAD_PARETO_REPORT.md` | `cf301e167ce00b720a60a89fcbc7c0726ea18b36c50117274e467ed51c637454` |

Weft canonical results digest, hash of the JSON with the self-hash field empty, is `8d091d3866ae5b07ee891b7ba50c80222a00a9bc973dd962bc6ec850841ae18d`. On-disk `param_count` is 19328 for A1 and 19296 for D. Ratio 0.998344, inside 5 percent.

## Pareto in one grid

Kernels deployable point estimates, accuracy and amortized FLOPs per correct answer:

| Arm | Correct | FPC amort | Quote | Role in the decision |
| --- | --- | --- | --- | --- |
| D | 200/220 | 6892 | 5/5 | Best matched-accuracy deployable point. P3 still fails. |
| B | 185/220 | 5059 | 0/5 | Cheaper than D and blind on quotation and wordplay. |
| E | 200/220 | 631524 | 5/5 | Same accuracy as D at about 92 times the D bill. |
| A1 | 175/220 | 714350 | 5/5 | Token baseline. |
| F | 50/220 | 16346 | 0/5 | Non-graph latent. Drops role, hops, and binding. |
| Ctrl-4 | 65/220 | 6097 | 5/5 | Wins all 15 Swahili rows by surface match. |
| Ctrl-6 | 205/220 | 109 | 0/5 | Ceiling only. Absent from the frontier. |

Weft point estimates on the other fixture: D matches A1 at 0.872075 and undercuts A1 on the formula bill. B is 0.804992 because quotation and wordplay are erased. The five seeds do not move a test answer, so the sign test cannot clear 0.05 after Holm. Both repos already print `DO_NOT_PROMOTE`. This audit agrees.
