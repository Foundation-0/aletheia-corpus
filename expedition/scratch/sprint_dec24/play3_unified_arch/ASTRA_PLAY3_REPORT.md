# ASTRA Play 3 | Unified adaptive depth and exact graph memory

**Recommendation** is to submit a research pilot to [Moissanite-Labs/weft-loom](https://github.com/Moissanite-Labs/weft-loom), under `experiments/typed-graph-depth-2026-12/`. Keep alphabet diagnostics in the record. The evidence does not support a kernel release or a general performance claim.

The proposed body is [PR_BODY.md](PR_BODY.md) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play3_unified_arch/PR_BODY.md`. The [experiment folder](deliverable/README.md), [results](deliverable/RESULTS.md), [scorecard](deliverable/results/scorecard.json) and [M1 Max post](deliverable/M1_MAX_CONVERGENCE_DIRECTIVE.md) are local. No PR, message, repository index edit or external upload was made.

Uncontrolled laptop. Board only, excluding CPU and RAM. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Decision

Five gates passed, two were partial and one was killed. The thresholds come from [the harvest, section 3.2](PLAY3_ORDA_ASKA_HARVEST.md). The unrounded inputs in the scorecard determine each decision. The point estimates do not guarantee population accuracy. The workload sizes, run order and engineering choices below were implementation decisions.

| Test | Pass | Kill | Observed | Decision |
| --- | --- | --- | --- | --- |
| Three and four hops | D ≥99% and gain ≥5 pp | Gain <2 pp | 100.00%, +71.875 pp | PASS |
| Contradiction AUROC | ≥0.995 | <0.98 | 1.0000 | PASS |
| Mixed tok/s, D/B | ≥0.95 | <0.80 | 0.899326 | PARTIAL |
| Board tok/J, D/B | ≥1.00 | <0.85 | 0.899775 | PARTIAL |
| Additional graph VRAM | ≤512 MiB | >1,024 MiB | 0 MiB | PASS |
| D minus five rewires, hops 2 to 5 | ≥10 pp | <3 pp | 97.1875 pp | PASS |
| Re-encoding at d−1 | Zero excess, ratio 1 | Ratio >1 | Worst ratio 1 | PASS |
| LUT4 tables | No forbidden pattern | Any hit | 202/202 failed | KILLED |

## What the 4B result establishes

A and B solved 9/32 hard queries. Lexical retrieval solved 7/32. D solved 32/32, returned the correct label after all eight edits and classified 24 positive and 24 negative consistency cases perfectly. The exact path is authoritative on dispatch. Dory preferred the certified label in all 144 structured cases after receiving the answer and proof. The combined system receives typed inputs. The result leaves independent neural reasoning untested.

The CPU cartridge uses exact tuple keys and signed, versioned clauses. Exact shortest-path search and one-to-six-hop composition share the same store. An order-cycle witness contains the new edge and a shortest return path. The verifier checks all added edges against the final batch. A prior inconsistent store triggers a full check. The measured 1,964-fact index added 847,872 RSS bytes and zero CUDA bytes. This measurement covers only the indexed workload.

R3 replaced one terminal edge per pair without changing the checkpoint. One clause check sufficed per update. The median of 800 CPU update calls was 7.9235 µs. The [edit receipt](deliverable/results/corridor.json) includes a separate 6 by 6 overlap sweep. The weft#565 quantity min(b,h) records local row overlap with a chosen horizon. It cannot certify arbitrary graphs on its own. A three-edge cycle spanning two edited rows provides a counterexample at local width one.

The router sees the supplied relation sequence, consistency flag and identifier format. It also evaluates positive support and margin at decode checkpoints. Every synthetic identifier triggered the order or novelty branch, including one-hop requests. The support interval from interp#39 is a heuristic on logits. Its theorem assumes balanced arrays and supplies no live neural impossibility test. The measured hop curves and trigger fractions are in RESULTS.md.

The frozen label choices survived entity renaming. Five degree-preserving memory rewires returned 2, 3, 0, 1 and 3 correct answers out of 64. Mean accuracy was 2.8125%, sample SD 2.0373 pp. Of 320 queries, 267 lacked a unique endpoint. The null tests the complete memory route, including its abstention policy. It does not isolate topology among equally reachable graphs.

The random schedule sent 133 structured requests and 11 empty text requests to memory, versus D's 144 structured requests. It reached 30/32 on hard chains. The high dispatch fraction limits evidence for router selectivity. A stronger follow-up would balance ordinary and structured traffic and match reachability across rewires.

## Wall time and energy

The release loader checked the read-only checkpoint, code and tokenizer digests. The static cache uses 768 slots and reverses only one packed projection at a time for prefill. The 4B run used the live chunk_lut4_gemv.cu, verified suffix lookup and the release's existing attention. Long-context WD-CSD remains a proposed separate comparison. No trained or packed parameters were written to the project.

An initial attempt exceeded 512 cache slots. A second attempt revealed an incorrect inverse layout permutation during prefill. I discarded its timings and corrected the inverse. Before restarting all arms, the reference and reusable sessions matched 1,048,576 logits byte for byte and the complete final cache. The 128-token copy check exercised 20 blocks and seven partial matches with identical final state.

The primary run used seed 819603, 156 requests, 685 outputs per arm and one warmed window per arm. Structured scores use a single closed-set token. Prose and code use greedy generation up to 48 tokens each. The 541 everyday tokens matched across A, B and D. The mean D routing check was 2.117 µs. The B and D text windows took 17.640 s and 17.617 s. There is no detectable quality loss on that sample.

C and D each added exactly 96 input tokens per structured query. B saw 51,099 input tokens and D saw 64,923. B reached 6.8622 tok/s and 0.08604 tok/J. D reached 6.1713 tok/s and 0.07742 tok/J. C reached 6.1679 tok/s. Similar C and D times suggest testing shorter proof encodings next. The study did not isolate padding or prefill cost in a separate ablation.

## Compact loop and algebra

The compact model followed the prior two-graph batch-one design with the auxiliary two-pass loss, trained for 400 steps at seed 11. All comparisons within a run froze one parameter set. The evaluation histories used fresh seeds 73611 and 74011, with no training overlaps. The graph and neural core consume aligned pointer histories. Order selects the pass floor. The timed path includes graph installation and solving after GPU confidence readout.

All four primary variants solved 711/711 hard three- and four-hop histories. On 512 identity or transposition networks, four passes and adaptive-only each solved 17. The hybrid and five passes alone each solved 512. Five dependency edges in the causal mask explain the gap without invoking a Lie-group theorem. There is no demonstrated incremental accuracy benefit from memory over the five-pass control here.

| Compact path | Overall | Early | Answers/s | Board answers/J |
| --- | --- | --- | --- | --- |
| Four | 80.66% | 0% | 2886.00 | 37.437 |
| Adaptive | 80.66% | 52.23% | 3445.18 | 44.660 |
| Adaptive plus memory | 100% | 52.23% | 2400.60 | 36.781 |
| Five | 100% | 0% | 2297.30 | 29.631 |

The first core windows were about one second long. For steadier sampling I repeated training and used one full warmup followed by eight identical traversals per arm, counting 20,480 answers for timing and 2,560 distinct histories for accuracy. Hashes of the trained weights differed between runs. The [replay](deliverable/results/replay.json) found zero changes in predictions, neural choices, depth flags or routing across all nine paired arms. Both sets of raw measurements remain available.

- **kernels#64**. Every LUT4 table failed F1 and N1 on the smallest exact power-of-two grid for its FP16 centroids. F3 hit 79 and F4 hit six. All other predicates had zero hits. All 202 tables mixed signs. A distinct serial FP32 replay matched 258,560 integer predictions. Map collisions and greedy drift are different claims.
- **weft-loom#63**. On J−I for d in 3, 4, 8, 12 and 16, all 38 rank settings matched the sparse width ratios. Re-encoding had unit distortion. Per-row and shared subsets reached d−r and d−r+1 at r ≥ 2, both d−1 at r = 1. The online adjacency remains lossless.
- **math0#378**. The four-row Walsh encoding had 54 zero and 16 magnitude-16 maximal minors. All binary blocks round-tripped. All 296 integer matrix steps agreed with CPU products and all 96 composed endpoint sets matched.
- **holosphere#36**. Separate complex128 replays gave maximum half-turn entries 3.69552 and 2.95e-15 at powers three and four. Swap entries were 3.75847 and 1.65e-14 at four and five. These are numerical checks of the study centres.
- **interp#39**. The observed A/B curve was 62.5%, 31.25%, 25%, 31.25%, 18.75% over one to five hops. C measured 87.5%, 50%, 31.25%, 12.5%, 6.25%. D reached 100% at every order with 100% dispatch.

## Release checks

All GPU runs went through the requested guard with CUDA device 0, offline mode, a 12 GiB memory floor, idle GPU admission and a 2,400-second limit. The device was the RTX 3080 Laptop GPU, SM 86, Torch 2.15.0+cu132. All 20 primary windows sampled at 99.999 to 100.001 Hz. The worst primary gap was 12.22822 ms. The nine initial core windows also passed the 50 ms limit. The final 4B and both compact runs released every allocated Torch byte and exited at 2 MiB by nvidia-smi.

The package includes 25 CPU tests in each requested mode, offline reconstruction of 1,248 decisions, all 29 power integrals, raw gzip JSON, the hardware checks and a SHA-256 manifest. The public Markdown and proposed PR body passed the strict duplicate-aware prose gate. The PR template's repository actions remain unchecked pending publication.
