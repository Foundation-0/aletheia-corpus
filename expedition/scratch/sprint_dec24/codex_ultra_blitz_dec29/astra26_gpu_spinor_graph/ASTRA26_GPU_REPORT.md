# ASTRA-26-GPU | Complex recurrence, typed memory and graphed decode

**2,304/2,304 exact graph answers, 31/2,304 scrambled.** Checkpointing brought training peak allocation from 546.99 to 235.62 MiB. The simultaneous training win held on 2/3 seeds. At B=128, C served 417,765 tokens/s against 5,951 for A. Both fit on the 8 GiB RTX 3080 Laptop GPU.

| Gate | Result | Finding |
| --- | --- | --- |
| G1 · serving | PASS | C beat A on all three metrics from B=1. C+G did so from B=8. |
| G2 · training | FAIL | All three metrics favored C-ckpt on 2/3. The gate requires 3/3. |
| G3 · retrieval | PASS | All six hop and distance groups at 100%. Worst pooled scrambled accuracy 3.125%. 72 causal comparisons. |
| G4 · phase | PASS | C+G and C each 652/768 exact. A 0, R 128. |
| G5 · WikiText-2 | PASS | Mean 1.947023 vs A 2.344238 nats/byte. Worst paired increase over C 0.000220. |
| G6 · audit | PASS | 3 byte-identical replays. 443 mutations killed, 0 survivors. Archive and checksum verification passed. |

The [sealed plan](PREREGISTRATION.json) uses seeds 24017, 24043 and 24089. Decisions use unrounded paired measurements. G1 requires wins on every seed at a batch size and all larger measured sizes. B=1 and an OOM within the grid are separate predictions. G3 pools equally sized seed sets within each distance and hop count. The three fits per architecture are task-specific. There is no claim of a single jointly trained checkpoint for all tasks. Three seeds give operational comparisons with little statistical resolution.

## G1 · 8,192-byte CUDA graph serving

![Serving throughput, efficiency and memory across batch sizes](SERVING.svg)

| B | Arm | ms/token | ms/batch step | tokens/s | peak MiB | tokens/J |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | A | 0.319753 | 0.3198 | 3,127.4 | 47.90 | 79.84 |
| 1 | C | 0.197187 | 0.1972 | 5,071.3 | 15.86 | 138.84 |
| 1 | C+G | 0.308628 | 0.3086 | 3,240.1 | 23.01 | 102.96 |
| 8 | A | 0.130941 | 1.0475 | 7,637.0 | 273.22 | 148.75 |
| 8 | C | 0.033478 | 0.2678 | 29,870.0 | 16.93 | 613.48 |
| 8 | C+G | 0.049107 | 0.3929 | 20,363.5 | 24.07 | 528.42 |
| 16 | A | 0.113453 | 1.8152 | 8,814.2 | 530.74 | 156.00 |
| 16 | C | 0.016249 | 0.2600 | 61,540.8 | 18.15 | 1,442.98 |
| 16 | C+G | 0.024418 | 0.3907 | 40,953.6 | 25.30 | 1,028.88 |
| 32 | A | 0.178803 | 5.7217 | 5,592.8 | 1,045.77 | 80.17 |
| 32 | C | 0.007896 | 0.2527 | 126,645.2 | 20.58 | 2,479.92 |
| 32 | C+G | 0.011992 | 0.3837 | 83,388.9 | 27.74 | 1,866.19 |
| 64 | A | 0.175749 | 11.2479 | 5,689.9 | 2,075.83 | 74.14 |
| 64 | C | 0.004056 | 0.2596 | 246,533.1 | 25.46 | 4,224.84 |
| 64 | C+G | 0.006203 | 0.3970 | 161,220.6 | 32.63 | 3,854.64 |
| 128 | A | 0.168027 | 21.5074 | 5,951.4 | 4,135.97 | 75.38 |
| 128 | C | 0.002394 | 0.3064 | 417,764.9 | 35.22 | 6,286.99 |
| 128 | C+G | 0.003507 | 0.4488 | 285,179.8 | 42.43 | 7,085.01 |

Times and energy pool the three runs by summing tokens, seconds and joules first. Peak is the largest live PyTorch allocation across seeds. The per-request latency for one generation step is the batch-step column. The amortized time per byte divides that latency by B. [DECODE.csv](DECODE.csv) contains all 54 full-precision seed cells including reserved memory, power and energy.

| Arm | Speed from B | Peak from B | Efficiency from B | All three | B=1 all three |
| --- | --- | --- | --- | --- | --- |
| C | 1 | 1 | 1 | 1 | PASS |
| C+G | 8 | 1 | 8 | 8 | FAIL |

At B=1, A took 0.31975 ms/byte, C 0.19719 and C+G 0.30863. At B=128, C delivered 70.20× A's throughput and 83.40× its energy efficiency. The live cartridge increased C's B=128 batch time by 46.5%. These measurements include autocast, argmax, actual prefix state and all detector, read and write operations for C+G. No L2 hit rate or DRAM utilization was measured. A smaller cache alone cannot establish the mechanism.

### B=1 by seed

| Seed | Arm | ms/token | tokens/s | peak MiB | board W | tokens/J |
| --- | --- | --- | --- | --- | --- | --- |
| 24017 | A | 0.3161798 | 3,162.76 | 47.897 | 32.56 | 97.13 |
| 24017 | C | 0.1846061 | 5,416.94 | 15.860 | 43.22 | 125.33 |
| 24017 | C+G | 0.3023101 | 3,307.86 | 23.006 | 37.41 | 88.42 |
| 24043 | C | 0.2145745 | 4,660.39 | 15.860 | 24.16 | 192.90 |
| 24043 | C+G | 0.3086141 | 3,240.29 | 23.006 | 30.74 | 105.40 |
| 24043 | A | 0.3282375 | 3,046.57 | 47.897 | 40.06 | 76.05 |
| 24089 | C+G | 0.3152133 | 3,172.45 | 23.006 | 26.27 | 120.77 |
| 24089 | A | 0.3151453 | 3,173.14 | 47.897 | 44.84 | 70.76 |
| 24089 | C | 0.1947050 | 5,135.97 | 15.860 | 42.18 | 121.77 |

C wins the three-way comparison against A at B=1 on every seed. **C+G fails the B=1 all-seed test** despite favorable pooled averages. The first seed lost on efficiency and the last lost on time by less than a microsecond. The latter margin may be within run-to-run variation. The strict rule counts it as a loss. At B=128 the higher pooled tokens/J for C+G than C is sensitive to measured power and arm order. C+G was slower, with no consistent efficiency advantage over C across seeds.

### Capacity beyond the grid

| Seed | Last successful B | First OOM B | Failure stage | Last peak MiB |
| --- | --- | --- | --- | --- |
| 24017 | 236 | 237 | allocate | 7,612.46 |
| 24043 | 236 | 237 | allocate | 7,612.46 |
| 24089 | 236 | 237 | allocate | 7,612.46 |

**FAIL for OOM by B=128.** Four BF16 KV layers with four 64-wide heads and 8,223 slots require 33,681,408 bytes per sequence, about 4.02 GiB at B=128. C's FP32 ring holds 44,032 bytes (43 KiB) per sequence. Online G adds 3,200 bytes of mutable state per sequence outside the ring. At B=128 the rings alone occupy 5.375 MiB. Peaks also include model storage, CUDA graph allocations, reset copies and temporary tensors. Driver memory and reserved allocator space can move the observed limit.

The extra A capacity run bisects integer B up to 256. It stages one real prefilled row on the host and replicates that prefix in independent KV slots. The adjacent success includes 32 steps of captured greedy replay. The recorded OOM belongs to this specific allocation and replay procedure. No extrapolated threshold was used.

For each timed cell the final Wiki weights prime 8,191 bytes from test windows cycled after 64 rows. Prefill runs in chunks of at most four sequences. The graph unrolls 32 greedy positions with a growing attention prefix or the exact delay ring at each position. Each replay starts from the same prompt. The reset is outside timing. The code checks every generated byte against a cached eager block and a warm replay. Each cell accumulates at least one active second with synchronization at block boundaries. First-token prefill and graph construction are excluded. This describes steady replay of short blocks on a fixed batch.

## G2 · matched Wiki training

| Seed | Arm | ms/step | peak MiB | board W | tokens/J | active Wh |
| --- | --- | --- | --- | --- | --- | --- |
| 24017 | A | 32.7162 | 339.4956 | 70.76 | 3,538.90 | 0.08231 |
| 24017 | C | 25.8584 | 546.9917 | 65.79 | 4,815.38 | 0.06049 |
| 24017 | C-ckpt | 37.2656 | 235.6167 | 69.17 | 3,178.23 | 0.09165 |
| 24043 | C | 21.4264 | 546.9917 | 62.89 | 6,079.09 | 0.04791 |
| 24043 | C-ckpt | 26.4902 | 235.6167 | 72.43 | 4,269.31 | 0.06822 |
| 24043 | A | 32.9884 | 339.4956 | 74.78 | 3,320.88 | 0.08771 |
| 24089 | C-ckpt | 26.3906 | 235.6167 | 67.00 | 4,632.72 | 0.06287 |
| 24089 | A | 32.4883 | 339.4956 | 76.94 | 3,277.25 | 0.08888 |
| 24089 | C | 19.9070 | 546.9917 | 75.91 | 5,420.73 | 0.05373 |

C-ckpt recomputes each dropout-free block during backward using reentrant activation checkpointing. Its per-step losses and final parameter digests matched ordinary C for each seed. On seed 24017 it lost both speed and efficiency to A. The 3/3 requirement therefore fails. Host contention and clocks were uncontrolled beyond the required guard. All completed runs are retained.

Each arm starts with the same 2,240,256 parameters. Four width-256 residual blocks use BF16 autocast, FP32 master weights, AdamW at 0.002, gradient clipping at 1 and no TF32. A uses Flash-only causal SDPA with RoPE. C uses the unchanged TwoSum Triton scan with delays (1,2), (4,8), (16,32), (1,1). R is the real-only control. H replaces the second block with three local attention heads and one global content head. The [original scan](kernel_scan.py), [model](models.py) and [sampling](stimuli.py) source hashes are pinned in the plan. Six throwaway updates precede 128 measured Wiki updates of 8,192 tokens. Peak live bytes include resident data and optimizer. [TRAIN.csv](TRAIN.csv) also lists phase and retrieval fits.

## G3 · held-out typed graph retrieval

| T | Distance | Hops | A | C / G-off | H | C+G | Scrambled | Null reads | Trigger precision |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4096 | 4000 | 1 | 1 | 1 | 2 | 384 | 10 | 384 | 94.21% |
| 4096 | 4000 | 2 | 0 | 2 | 2 | 384 | 3 | 75 | 93.87% |
| 4096 | 4000 | 3 | 2 | 1 | 3 | 384 | 1 | 16 | 93.84% |
| 8192 | 8000 | 1 | 2 | 1 | 0 | 384 | 12 | 384 | 81.31% |
| 8192 | 8000 | 2 | 0 | 2 | 1 | 384 | 3 | 78 | 81.49% |
| 8192 | 8000 | 3 | 1 | 0 | 5 | 384 | 2 | 17 | 81.97% |

Each row contains 384 predictions from 192 matched prompt pairs. The second prompt changes only the terminal destination. Both predictions were correct in 1,152/1,152 pairs for C+G. The shuffled arm scored 1.345% overall. It permutes destinations across the occupied labeled edges at each detected query, allowing fixed points. The null-read column counts completed traversals, including wrong answers. Missing paths fall back to C, which also supplies every G-off prediction. A uniform guess among 64 entity bytes gives 1.5625%. Permutation fixed points, random destination collisions and fallback mean the null need not equal that rate. See [per-seed counts](RECALL.csv).

The training generator uses eight edges in 128 bytes, with a schedule cycling through one, two and three hops. A, C and H receive 256 matched updates of 64 rows, with full-vocabulary CE on the final query. The trigger trains separately for 600 Adam updates on the first 1,024 short prompts with explicit event supervision. It receives the last twelve coarse byte classes, a 32-unit ReLU layer and five outputs for no event, write and three query depths. Its 2,501 weights and biases amount to 0.112% of the 2,240,256-parameter core. Integer-quantized weights support exact agreement between CPU replay and the online classifier.

Training uses entity bytes 128–191, words such as `set` and `get`, ASCII colon, slash, equals or minus separators, and space or tab stops. Testing uses bytes 192–255, new phrases including `points to` and `trace from`, vertical bar, tilde, plus or caret separators, and newline or carriage return stops. Digit relations and operand order remain shared. The trigger sees coarse byte classes, obscuring literal words, delimiters and entity identity. The four most recent entity or digit operands supply the actual bytes. The model learns when to act and how many relations to traverse. The byte classes, operand order, copy operation and traversal algorithm are designed into the interface.

Each long prompt has 48 sources and two distinct relations per source, plus near misses and random filler. The first required destination is exactly 4,000 or 8,000 positions before the decision. Further links occur earlier in the prefix. The 128-entry FIFO is local to each sequence. A read resolves each key and relation to the newest completed edge strictly before the current position. It performs at most three lookups. On a hit the decoder selects the returned byte. For likelihood and causality evaluations its logit is 32 and every other logit is zero. Misses retain the dense logits.

**Limits of the result.** Trigger event precision was 87.344% and recall was 100.000% across 223,488 annotated events. The detector produced 32,384 additional events despite the perfect final answers. The dense arms have no direct copy path and receive no positive training targets for the held-out bytes. Their last ten training losses averaged between 4.21 and 4.28 nats, near log(64). This comparison cannot isolate length generalization from vocabulary shift or establish automatic extraction of facts from prose. It establishes exact copying and traversal on a typed byte protocol with supervised boundaries.

**Causality.** All 72 paired tests changed every byte after the cut, including a 32-byte suffix after final queries. They cover query positions, mid-context positions and write boundaries. Maximum absolute discrepancy was 0. SHA-256 digests of dense and fused FP32 logit vectors matched bitwise. Earlier reads cannot depend on later bytes because the detector window ends at the current byte and the lookup precedes commit. Separate probes cover same-position exclusion, relation collisions, replacement and eviction. Captured GPU updates on short records and held-out queries at both distances had zero event or route mismatches against the reference. These tests sample causal cuts. They do not exhaust every possible input.

## G4 · cached mod-32 extrapolation

| Seed | A | R | C | C+G | Trigger events |
| --- | --- | --- | --- | --- | --- |
| 24017 | 0 | 0 | 183 | 183 | 0 |
| 24043 | 0 | 0 | 213 | 213 | 0 |
| 24089 | 0 | 128 | 256 | 256 | 0 |

Each seed covers 256 combinations of phase and odd stride. The ASTRA-24 joint training schedule uses 512 updates on 128-byte phase and needle sequences. From two initial bytes the cached model must generate through position 4,096, a 32× length extension. An early stop is allowed only once every trajectory in that batch has failed. The offline audit runs the learned classifier on the actual C histories and checks the entire emitted stream. With no event, the next input stays identical at every step, so the same cached rollout is valid for C+G. The result preserves the phase advantage in this controlled task.

## G5 · WikiText-2 at 8,192 bytes

| Seed | A | C | C+G | Δ vs C | Writes | Query triggers | Overrides |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | 2.33782009 | 1.95191108 | 1.95213108 | 0.00021999 | 20 | 1596 | 4 |
| 24043 | 2.37325443 | 1.93439814 | 1.93439814 | 0.00000000 | 0 | 1733 | 0 |
| 24089 | 2.32164079 | 1.95454068 | 1.95454068 | 0.00000000 | 0 | 1484 | 0 |

The offline raw v1 splits use UTF-8 of newline-joined nonblank rows. The original parquet digests, split hashes and sampled windows match ASTRA-24. Each seed has 128 train, 32 validation and 64 test windows with replacement. Test losses are next-byte nats over each complete window, averaged by seed. The cartridge processes every prefix with no domain flag. It overrode the logits at 4 of 1,572,864 test positions. The 0.005 non-degradation tolerance passed on all seeds. This is a small measured cost on this corpus. Windows overlap, and there is no evidence of an improvement in everyday language modeling from this cartridge.

## G6 · evidence, energy and replay

The preregistration SHA-256 is `4007f69e900442d8205da7830269fa98d329ca93982988c396d975407031280e`. Its recorded seal time precedes every GPU start. All 15 worker attempts used the guard with 12 GiB minimum available RAM, an idle GPU check and a 900 second timeout. Final allocated CUDA bytes were zero and post-exit board use was 2 MiB after every worker. The [worker ledger](WORKERS.csv) gives timings and telemetry coverage. The guard queue waited for host headroom between runs.

**Board power only.** GPU 0 NVML power was polled through pynvml about every 5 ms and at synchronized measurement endpoints. The audit integrates the timestamped mW samples by trapezoids within each active interval, with no idle subtraction. Active joules divided by tokens give J/token. The reciprocal gives tokens/J. The sum of the 15 successful worker traces was 7.7086 Wh, of which 3.9633 Wh fell inside timed spans. Worker traces include untimed work between meter initialization and shutdown. They exclude CPU, system RAM, PSU losses and other wall power. Sensor smoothing, arm order and variable laptop clocks can influence one-second samples. Read tokens/J as a board-level measurement for this run.

Three isolated CPU replays, including optimized and warnings-as-errors modes, produced byte-identical output with SHA-256 `42a773379268740866d1977e239db95a12ea2dd2f9cdf4859ddd81e63c5af940`. The audit checks receipts, model and input pins, energy unit conversions, per-arm tables and gate calculations. It reconstructs the held-out prompts, evaluates a second implementation of the detector and graph, replays phase bytes, and rechecks masked Wiki inputs and hit locations. Dense model outputs and raw board telemetry remain measured evidence. A checksum authenticates file consistency within this bundle. It cannot certify the original machine or independently date the seal.

The mutation suite killed 60 structural and 108 consistency changes, plus 162 numerical changes to independently recomputed meter quantities and 113 decision-changing boundary cases. Zero survived. These are in-memory predicate tests with baseline controls. They do not count whole-file checksum failures as scientific decisions. [Instructions](README.md) cover CPU verification and optional fresh reproduction.
