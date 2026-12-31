# ASTRA-71 preparation report

**CPU preparation passed. GPU measurements are pending.** With the same 4,542 reference tokens, DAWG-16 took 1,916 steps against 2,433 for prompt-only PLD-8, a 21.25% reduction. DAWG-12 took 1,922. The last four lanes saved just six steps, all in structured traces. Compare K=12 closely with K=16 on hardware.

All 476 cold-prose steps per width bypassed speculation. Inclusive CPU drafting averaged 1.94–1.95 µs per cold step. Establishing a cold latency regression below 1%, zero real-model token differences, or a 2–3× throughput gain requires the GPU run. All preparation commands used an empty `CUDA_VISIBLE_DEVICES`. No GPU queries, GPU runtime initialization, device allocation, kernel launches or board sampling occurred.

## Phase 2 launch

Run from this directory **only after ASTRA-70 releases GPU 0**.

```bash
CUDA_VISIBLE_DEVICES=0 "$HOME/.venvs/aletheia-gpu/bin/python" -I -B src/run_gpu_bench71.py --gpu
```

[Preregistration](PREREGISTRATION_GPU71.json) pins the workload, harness, runtime sources, checkpoint digest and guard. The [dry run](receipts/dry_run.json) checked 6,374 prompt tokens and 120 scheduled runs. The host guard checks RAM, pressure and GPU idleness under its exclusive heavy-loader lock. The worker validates the checkpoint through the shipped loader, compiles locally and compares all six widths bytewise against scalar packed projections for every format and matrix shape.

Each task gets one prefill and five timed generations from the same reset snapshot. Order rotates by task. The base and PLD-8 use the shipped Session. All arms use greedy batch-one decoding, four loops, EOS 2 or 11 and a 512-token limit. Synchronized wall time includes index creation and updates. It excludes prefill, graph construction, warmup and hashing. Each arm must match the base token IDs **including length** and final hashes of all four cache stores. The cold gate requires each tree arm's pooled six-task time divided by pooled base time to be strictly below 1.01.

The worker saves per-task IDs, timings, raw 5 ms target NVML samples, peak reserved memory and bracketed trapezoidal board energy in `gpu_runs/<timestamp>/`. Sampling must average at least 160 Hz with no gap over 200 ms. Laptop power is uncontrolled and excludes host CPU and RAM. The process must release all live tensor allocations and leave under 50 MiB reserved. After exit the supervisor checks for no compute processes and less than 50 MiB **above the idle baseline**, recording both absolute readings. See `kernel_parity.json`, `summary.json` and `teardown.json` in that run directory. A failed parity, telemetry, cleanup or cold gate exits nonzero.

## Offline acceptance

The [24 tasks](bench/real_workloads.json) use five CPython edits and one PyTorch CUDA edit, six two-excerpt technical questions, six executable JSON Lines traces and six original low-overlap writing prompts. [The builder](bench/make_workloads.py) extracts public source and docstrings from local CPython 3.14.8 and PyTorch 2.15.0 installations. Each sourced task carries repository links. Licenses are in `bench/`. Each reference is a separate field. Only the release's user-turn template and prompt enter prefill. The offline oracle reveals reference tokens after the draft is fixed, then appends committed tokens only. Every reference plus EOS fits. These are edited, computed or authored continuations, so acceptance depends on this corpus and does not predict the model's exact continuations.

The run used the release tokenizer JSON with tokenizers 0.23.3. Linear PLD calls the release's `v4_turbo/lookup.py` directly, with last eligible prompt occurrence, suffix lengths 12 down to 4 and K−1 candidates. DAWG indexes the prompt and generated history. K includes the pending root. I chose minimum match 3, maximum depth 8 and at most 3 children. The general API defaults to minimum match 2. Both arms return to scalar decoding if the output budget cannot hold a full block. No budget fallback occurred in replay.

**Hits** count accepted draft tokens per target step. **Out** includes the correction or bonus, so Out = Hits + 1. Both use pooled step counts, including bypasses. **Draft** measures lookup and proposal construction in µs/step. **Incl** adds build and online updates. Timings exclude the oracle and use the median of nine repetitions per task, pooled by step on an i9-11900H. **KiB** is the mean final retained Python object graph per index, deduplicated by identity, excluding temporary proposals and allocator slack. **Skip** is scalar step percentage. **Forks** counts steps with at least two siblings. [Full results and individual commit lengths](receipts/replay.json) retain unrounded values.

| Regime | Arm | Steps | Hits | Out | Draft | Incl | KiB | Skip % | Forks |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| code | pld4 | 559 | 2.114 | 3.114 | 0.99 | 9.40 | 651.4 | 25.04 | 0 |
| code | pld8 | 361 | 3.823 | 4.823 | 1.17 | 14.68 | 722.4 | 38.78 | 0 |
| code | tree8 | 334 | 4.213 | 5.213 | 10.23 | 23.37 | 549.0 | 32.04 | 4 |
| code | tree12 | 311 | 4.598 | 5.598 | 11.19 | 25.93 | 549.4 | 34.41 | 4 |
| code | tree16 | 311 | 4.598 | 5.598 | 11.07 | 25.38 | 549.4 | 34.41 | 4 |
| rag | pld4 | 509 | 0.092 | 1.092 | 1.61 | 9.92 | 536.4 | 95.28 | 0 |
| rag | pld8 | 503 | 0.105 | 1.105 | 1.60 | 10.10 | 604.9 | 96.42 | 0 |
| rag | tree8 | 472 | 0.178 | 1.178 | 1.98 | 6.68 | 288.9 | 94.07 | 3 |
| rag | tree12 | 472 | 0.178 | 1.178 | 2.13 | 6.83 | 289.2 | 94.07 | 4 |
| rag | tree16 | 472 | 0.178 | 1.178 | 2.17 | 6.85 | 289.2 | 94.07 | 4 |
| structured | pld4 | 1150 | 0.538 | 1.538 | 1.58 | 5.93 | 660.7 | 67.30 | 0 |
| structured | pld8 | 1093 | 0.618 | 1.618 | 1.60 | 6.43 | 745.1 | 70.81 | 0 |
| structured | tree8 | 686 | 1.579 | 2.579 | 12.80 | 19.05 | 523.9 | 43.00 | 131 |
| structured | tree12 | 663 | 1.668 | 2.668 | 15.26 | 21.91 | 525.3 | 44.49 | 178 |
| structured | tree16 | 657 | 1.693 | 2.693 | 16.75 | 23.53 | 525.9 | 44.90 | 178 |
| cold | pld4 | 476 | 0.000 | 1.000 | 1.56 | 2.17 | 55.7 | 100.00 | 0 |
| cold | pld8 | 476 | 0.000 | 1.000 | 1.54 | 2.06 | 56.2 | 100.00 | 0 |
| cold | tree8 | 476 | 0.000 | 1.000 | 0.95 | 1.95 | 65.9 | 100.00 | 0 |
| cold | tree12 | 476 | 0.000 | 1.000 | 0.95 | 1.94 | 65.9 | 100.00 | 0 |
| cold | tree16 | 476 | 0.000 | 1.000 | 0.95 | 1.94 | 65.9 | 100.00 | 0 |

The structured tasks account for 178 of the 186 branched DAWG-16 steps. Code mainly benefits from long repeated spans. RAG bypassed 94% of steps. The comparison changes both indexing policy and branching, so it cannot attribute the entire gain to branching. At the brief's historical 36.885 tok/s, 1% of a scalar step is about 271 µs. The measured cold drafter cost is small against that budget, but excludes host scheduling and any extra verification in real generations.

## Correctness and Dory state

- [The online automaton](src/dawg_tree.py) stores one terminal endpoint per prefix. A suffix-link subtree contains precisely its class's end positions. A clone splits a link, receives the old child and carries no terminal of its own. Count and latest endpoint are subtree sum and maximum. Transition frequency is the destination's count. This representation gives amortized O(1) extension under standard hash-table assumptions and O(L) space. Aggregates are lazy. The first read can traverse the subtree after an append, then reads use the cached epoch. This avoids quadratic eager counter updates on runs of equal tokens.
- The live suffix starts at the last state and drops through suffix links until it has a continuation. A weak match returns the root alone before allocation of a frontier. Best-first ranking multiplies empirical transition probabilities along a path with a factor of 0.90 per edge. Ties favor recency, then smaller token and parent IDs. Every mask row contains exactly the node and its ancestors.
- The pending root is the last known token and has no KV entry yet. At node u the target selects the first maximum, or samples target softmax once for the stochastic API. Following a matching child extends the same sequential prefix. Induction gives the same stream given equal path logits and, for sampling, the same draw sequence and arithmetic. A miss, leaf, EOS or budget boundary ends the walk. The emitted length is 1 through D+1. Gather indices cover root through the last evaluated node. The final prediction remains pending.
- The release configuration and `modeling_dory2.py` specify 23 Gated DeltaProduct (GDP), 6 full NoPE grouped-query attention and 23 squared-ReLU MLP layers. Four passes over layers 14–37 between 14 input and 14 output layers yield **56 GDP, 15 attention and 53 MLP calls**. The shipped `per_loop` cache uses index + 52 × loop for repeated layers. There is no sliding window or rotary offset to update.
- [Tree execution](src/tree_runtime.py) batches packed projections including the W8 head in one model forward. The 77 BF16 adapters use the shipped reduction kernels in groups of at most eight. Norms and GDP steps retain scalar shapes. Each GDP node loads its parent's width-four convolution history (three BF16 taps × 11,264 channels) and FP32 state (96 × 64 × 32), applies the three Householder updates and saves both tensors. The root starts from committed state. Only the selected endpoint survives. Snapshot storage is 364.875, 547.313 and 729.750 MiB for K=8, 12 and 16.
- Full attention uses 24 query and 8 KV heads of width 128. The runtime converts each exact ancestor mask into ordered gather indices. It places that path at contiguous offsets after the committed prefix and applies scalar SDPA through the node's depth, preserving scalar reduction positions. Commit rewrites the scratch columns from the accepted path, zeros the rest, and advances the cursor by the emitted count. Unused graph lanes are masked out of selection. A single graph replay still contains serial state work and per-node attention. Their cost and graph memory remain hardware risks.

## CUDA and arithmetic

[The kernel](src/tree_lut4_gemm.cu) consumes the existing v4-Turbo complete-byte permutation without requantization or extra checkpoint weights. It preserves D64 then H64 with 1/8 normalization, low nibble first, half2 centroid × FP16 group scale, ordered FP32 FMAs, warp shuffles 16 through 1, final (0+2)+(1+3) warp pairing and BF16 rounding. Each four-row CTA reads one uint4 per worker per 1,024 columns and stages 64 scales once. All K vectors reuse those weights. The transform and W8 pins support every requested width.

The [compile log](receipts/nvcc.txt) records nvcc 13.4.92, sm_86, 13 entries, RC 0, zero warnings and zero spills. For N output rows and I inputs the codes and scales cost W = NI(1/2 + 2/64) bytes. Useful dot work is 2KNI FLOPs. Weight intensity is 64K/17 FLOP/B. Versus K scalar calls the saving is (K−1)W, excluding centroid tables, transform and activations. The [arithmetic receipt](receipts/tile.json) also accounts for the packed dot kernel's unique and requested bytes. Unique bytes count W + 32 + 4KI + 2KN. Requested bytes count W + (N/4)(32 + 4KI) + 2KN before cache effects.

| K | LUT registers/thread | Weight FLOP/B | Weight bytes saved at I=N=3072 | Unique FLOP/B | Requested FLOP/B |
|---:|---:|---:|---:|---:|---:|
| 1 | 40 | 3.765 | 0 | 3.751 | 1.303 |
| 2 | 40 | 7.529 | 5,013,504 | 7.474 | 1.578 |
| 4 | 52 | 15.059 | 15,040,512 | 14.840 | 1.763 |
| 8 | 72 | 30.118 | 35,094,528 | 29.257 | 1.874 |
| 12 | 128 | 45.176 | 55,148,544 | 43.267 | 1.914 |
| 16 | 168 | 60.235 | 75,202,560 | 56.889 | 1.934 |

These are logical reads. Actual DRAM traffic depends on caching, transaction granularity and scheduling. K=16's 168 registers per thread also limit occupancy. No bandwidth measurement is implied.

## Verification receipts

| Check | Result |
|---|---|
| [Independent oracle](receipts/verification.json) | 103 sequences, 1,226 prefixes, 41,603 positive substring queries with absent controls, 10,928 suffix links, zero differences. Exhaustive end positions, counts, recency and transition frequencies per prefix. |
| Tree and target | 1,235 draft cases plus external contexts. Exact ancestry, transitivity and sibling isolation. 800 greedy and 800 seeded stochastic trees, including 356 greedy root misses, 203 full-depth paths and 141 nonconsecutive walks. Zero token or gather mismatches. |
| Dory hybrid | PyTorch 2.15.0+cpu, full released schedule with reduced dimensions and random weights, CPU linear stand-ins and reference GDP. All 32 tested nodes matched sequential logits and 142 cache tensors each. 26 paths were nonconsecutive. The actual generation controller also passed all 72 oracle-driven tree cases and 1,840 speculative blocks. |
| Kernel math | Four rows from the checkpoint's first GDP K projection. 12,288 decoded weights and 64 FP32 values matched between scalar and tiled CPU emulations with post-rotation inputs. CUDA execution and full-model logit equivalence remain untested. |
| Replay | An independent backward scan reproduced all 10,933 step lengths across 120 task/arm pairs. |
| [Mutation suite](receipts/mutations.json) | 134 distinct executable DAWG, draft, mask, walk and sampling mutations killed, 0 survivors. 127 oracle disagreements and 7 runtime failures. No syntax or hash failures counted. |
| [R4 parity](R4_PARITY.json) | Both programs returned 0 with empty stderr and identical stdout hashes in isolated, optimized and warnings-as-errors modes. AST scan found zero bare assertions across 11 Python files. |
| [Integrity](SHA256SUMS.txt) | `sha256sum -c SHA256SUMS.txt` returned 0. Manifest includes implementation, corpus, report and receipts. It excludes itself, the supplied brief and the live session log. |

### Reproduce on the prep host

The replay uses the installed release environment. The hybrid test explicitly selects a cached CPU-only torch wheel before importing torch. `CPU_TORCH_ROOT` can point to an unpacked CPU wheel on another host. Fresh timing values vary.

```bash
export CUDA_VISIBLE_DEVICES=""
P="$HOME/.venvs/aletheia-gpu/bin/python"
"$P" -I -B src/run_gpu_bench71.py --dry-run
"$P" -I -B src/replay.py > replay.local.json
"$P" -I -B run_r4.py
sha256sum -c SHA256SUMS.txt
```
