# ASTRA-28-GPU · ComplexSpinor with English graph memory

**The six gates did not all pass.** The combined system answered 5,331/6,144 prompts correctly (86.77%). The preregistered retrieval decision applies to each suite and distance independently. The failing cells were 4096/two, 4096/three, 8192/two, 8192/three. The study uses controlled English, with new names and sentence forms but shared relation nouns and a fixed operand order.

| Gate | Test | Decision | Evidence |
| --- | --- | --- | --- |
| G1 | Training | PASS | 3/3 strict wins with loss and digest parity |
| G2 | Held-out prose | FAIL | 4/8 cells meet all thresholds. 192/192 exact causal cuts |
| G3 | Shared weights | PASS | 3/3 seeds meet both NLL and phase criteria |
| G4 | Serving | PASS | First all-seed winning suffix starts at B = 8. B = 1 wins on 0/3 seeds |
| G5 | Ablations | PASS | All three routers evaluated. 2/2 overwrite controls meet the collapse criterion |
| G6 | Audit | PASS | 998 mutations killed, zero survivors and three identical audit outputs |

The original [plan](PREREGISTRATION.json) was sealed before GPU work with SHA-256 `49cfa464526b313bda6ee5537727b4017474f271bedc4ff02ee9b56bebf3a4ec`. A subsequent [implementation correction](CORRECTION.json) addresses three malformed counterfactuals discovered after scoring. All original rows remain available. No checkpoint, gate, seed or sample was removed or selected for performance.

## Training and numerical parity

The training-only comparison uses the pinned ASTRA-26 TwoSum kernel, model and WikiText-2 raw-v1 windows. All arms start from identical CPU initialization within seed. Each uses 2,240,256 FP32 weights, BF16 autocast, disabled TF32, fused AdamW at 0.002 with decay 0.01, global norm clipping at 1, B = 1 and T = 8,192. A uses causal Flash-only SDPA with RoPE. C uses four complex scan blocks with delay pairs (1,2), (4,8), (16,32) and (1,1).

Six discarded warm-up updates precede 128 measured steps on fresh weights. C-selckpt replays pre-normalization, QKV, scan, gating and output projection with a reentrant checkpoint. The residual addition and FFN stay outside it. Allocated peaks include resident inputs, optimizer state and live tensors. This loop retains the previous hidden output until reassignment on the following update, so the contemporaneous A peak is the comparator. G1 requires a strict win in each column on every seed.

| Seed | Arm | ms/step | MiB | tok/J | NVML W | Wh |
| --- | --- | --- | --- | --- | --- | --- |
| 24017 | A | 32.387 | 347.496 | 3572.9 | 70.79 | 0.08152 |
| 24017 | C | 19.874 | 554.992 | 6132.1 | 67.22 | 0.04750 |
| 24017 | C-selckpt | 24.561 | 285.370 | 4512.4 | 73.91 | 0.06455 |
| 24043 | C | 19.830 | 554.992 | 6660.6 | 62.02 | 0.04373 |
| 24043 | C-selckpt | 24.523 | 285.370 | 4370.0 | 76.44 | 0.06665 |
| 24043 | A | 32.677 | 347.496 | 3240.5 | 77.36 | 0.08988 |
| 24089 | C-selckpt | 24.578 | 285.370 | 4959.6 | 67.20 | 0.05873 |
| 24089 | A | 32.829 | 347.496 | 3245.4 | 76.89 | 0.08975 |
| 24089 | C | 19.980 | 554.992 | 5468.3 | 74.98 | 0.05327 |

Across 384 paired updates, maximum absolute loss difference was 0.0. All three final FP32 parameter SHA-256 digests agree between C and C-selckpt. [PARITY.csv](PARITY.csv) lists them. Uncheckpointed C was faster on all three seeds. No W worker contributes a checkpoint to downstream evaluation.

## One joint core per seed

Each of A, C and the real-channel recurrent control R trains for 640 joint updates per seed. Every update adds mean next-byte CE on 16 × 256 random WikiText training windows and 32 × 128 mod-32 trajectories to 0.25 times masked CE on eight short relational episodes padded to 256. Wiki windows are short during joint training and 8,192 bytes during evaluation. The training and test regimes differ from the long-window W comparison.

Each `weights/C<seed>.npz` contains one final C core and three independently fitted router heads. Only the combined head is deployed. The ablations and bare C use the exact same core. The router fitting stage freezes the joint core and uses cached states of the 5,120 short training episodes per seed. It has no gradients into C. All evaluations check the array digests on load. The router and core were trained in two stages, with all three tasks present throughout core training.

The combined router has **15,976 parameters** (0.7131% of the core, 63,904 FP32 bytes). Each single-input ablation has 11,880. No core parameter is added. The 16-wide bias-free projection uses `wd_q = 0.01 × 256 / input_width`, giving 0.005 for combined and 0.01 for either ablation. The other layers use decay 0.01. Each fit uses 512 AdamW steps at 0.003 with 1,024 sampled word tags and 256 clause decisions per step. Labels come from annotated T1 words, punctuation and arities including ordinary negative sentences. No test entity dictionary, relation lookup or sentence matcher is used at inference.

The bare feature is the input embedding centered on the 256-row vocabulary mean. The equilibrium feature is the final normalized four-block state minus the causal eight-position moving average, including the current position and zero left padding. Here equilibrium denotes this finite-depth feature. There is no separately solved fixed point. The projection feeds a 112 → 64 → 5 SiLU word classifier on up to seven left-aligned alphabetic bytes with the first position scaled by four. Its salience tags identify other, entity, mentor, friend and partner. A learned 3 → 32 → 3 event MLP sees entity and relation counts and a question-mark indicator. The event head is supervised on gold counts and consumes predicted counts at inference.

**Structured operations.** ASCII word boundaries, the 96-byte clause window, arity checks, subject before object, and reversal of nested “of” relations are fixed. Entity tags act as hard pointers to the original contiguous words. No span longer than seven letters or multiword name is accepted. On period, question mark, exclamation mark or line feed, valid writes commit to a 32-entry FIFO. A key packs up to seven ASCII letters in little-endian order and appends two relation bits. Keys are injective over the supported spans. Updating an existing key replaces its value without moving its slot. A successful query traverses up to three earlier commits. Each copied byte receives logit 32 and every other byte zero. Greedy feedback updates the normal recurrent state, and misses retain dense logits.

## Unseen names, phrasings and temporal facts

The sealed [generator](prose.py) specifies 48 training names and 48 disjoint held-out names. No held-out name occurs as an independent ASCII word, case-insensitively, in the pinned WikiText training split. The relational alphabet is printable ASCII. Untouched raw WikiText and mod-32 tasks retain their original bytes. Test distractors are sampled, normalized WikiText test sentences. The process removes non-ASCII characters and markup, and can leave imperfect sentence fragments.

For example, training uses “Arthur has Rose as a mentor.” and test uses “For Opal, Lola now serves as a mentor.” Question frames differ between splits. Relation nouns and the nested “of” grammar recur. This tests compositional transfer within a narrow English construction. It does not establish open-domain relation extraction, unseen relation vocabulary, or arbitrary word order.

Each prompt has 16 facts, a competing relation from the queried subject and a final question. The first required fact ends exactly 4,000 or 8,000 bytes before the final question mark. In overwrite cases that distance refers to the old fact. The replacement occurs later. The other required edges can occur in different orders. Per suite and length, each seed supplies 128 counterfactual pairs. Each pooled cell contains 384 base questions and 384 matched same-length destination substitutions. A matched pair is one sampling unit. The accuracy column scores 768 individual decisions, and the paired column requires both to succeed. Seven greedy bytes are stored, with exact comparison over the reference length and no EOS criterion. Full copied-span equality is also recorded.

| T | Suite | C+G-NL | Accuracy | Both | A hits | C hits | Shuffle hits | Stale |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4096 | one | 682/768 | 88.80% | 318/384 | 0 | 0 | 42 | — |
| 4096 | two | 650/768 | 84.64% | 308/384 | 0 | 0 | 5 | — |
| 4096 | three | 613/768 | 79.82% | 292/384 | 0 | 0 | 0 | — |
| 4096 | overwrite | 706/768 | 91.93% | 334/384 | 0 | 0 | 43 | 40 |
| 8192 | one | 697/768 | 90.76% | 326/384 | 0 | 0 | 45 | — |
| 8192 | two | 652/768 | 84.90% | 307/384 | 0 | 0 | 1 | — |
| 8192 | three | 639/768 | 83.20% | 307/384 | 0 | 0 | 0 | — |
| 8192 | overwrite | 692/768 | 90.10% | 323/384 | 0 | 0 | 54 | 48 |

G2 requires at least 653/768 exact answers, a margin of at least 60 percentage points over each comparator and scrambled accuracy ≤10% in every cell. The null shuffles occupied target spans with a seeded uniform permutation at query time. Fixed points are allowed. Keys, queries and fallback stay fixed. Clean full copied spans matched the reference 5,331 times.

### Error accounting and salience

Of 813 mistakes, 30 lack the exact query parse, 88 return the stale span after a correct query parse, and 451, 174, 70 respectively lack the first, second or third required commit when traversed in order. 0 remain outside those categories. This is an ordered trace classification. [FAILURES.csv](FAILURES.csv) gives each seed and cell.

| Router | Trigger | TP/predicted | Precision | TP/gold | Recall | Full parse/gold |
| --- | --- | --- | --- | --- | --- | --- |
| C+G-NL | write | 89372/96578 | 92.54% | 89372/98304 | 90.91% | 89372/98304 |
| C+G-NL | query | 6114/6114 | 100.00% | 6114/6144 | 99.51% | 6114/6144 |
| bare | write | 86460/97864 | 88.35% | 86460/98304 | 87.95% | 86460/98304 |
| bare | query | 5804/5866 | 98.94% | 5804/6144 | 94.47% | 5804/6144 |
| equilibrium | write | 53635/59319 | 90.42% | 53635/98304 | 54.56% | 53614/98304 |
| equilibrium | query | 6026/6026 | 100.00% | 6026/6144 | 98.08% | 6024/6144 |

A trigger is a valid emitted action at the correct punctuation byte with the correct action type. Full parse also requires the exact subject, relation or chain, and object for a write. The denominator includes mistaken actions on distractors. Raw event coordinates permit recomputing counts. Head ablations below use the same scored prompts. Bare salience still uses graph memory, whereas bare C has no graph.

| T | Suite | Bare features | Equilibrium features | Combined |
| --- | --- | --- | --- | --- |
| 4096 | one | 87.50% | 52.60% | 88.80% |
| 4096 | two | 81.38% | 30.60% | 84.64% |
| 4096 | three | 71.74% | 16.93% | 79.82% |
| 4096 | overwrite | 87.11% | 54.82% | 91.93% |
| 8192 | one | 87.50% | 59.11% | 90.76% |
| 8192 | two | 82.03% | 27.34% | 84.90% |
| 8192 | three | 77.73% | 20.05% | 83.20% |
| 8192 | overwrite | 88.41% | 56.25% | 90.10% |

| T | Policy | New correct | New accuracy | Old returned | Stale error |
| --- | --- | --- | --- | --- | --- |
| 4096 | C+G-NL | 706 | 91.93% | 40 | 5.21% |
| 4096 | first | 52 | 6.77% | 694 | 90.36% |
| 8192 | C+G-NL | 692 | 90.10% | 48 | 6.25% |
| 8192 | first | 40 | 5.21% | 700 | 91.15% |

“first” keeps the first write per key. G5 requires intact accuracy ≥85%, first-write accuracy ≤15% and stale error ≥85% at each distance. Reporting all three feature ablations is required. Combined superiority is not a gate.

**Causality.** All 192 paired tests changed every byte strictly after the cut including the appended suffix. Cuts include earlier facts, interior positions and the final question. 83 original cuts had a graph hit at the cut. The maximum absolute difference through the cut was 0.0. Both dense and patched FP32 arrays had identical paired SHA-256 in 192/192 cases. [CAUSAL.csv](CAUSAL.csv) and N receipts contain the evidence.

### Implementation correction

The initial generator used a substring search for the object. In three paired replacements, “Bria” matched the start of subject “Briar.” CPU replay caught the malformed names. After the first scoring pass, a whole-word repair was sealed as `4bd2f24c29a328f446c105514b3455dce9b9ba504d131d6583ef2788031dcf30`. Only these three substitutions were rescored with the original model files, seeds, neighbors, tensor shapes, labels and null seeds. The base rows received corrected offset metadata. None of these three was sampled for causal cuts or serving.

Combined correct answers changed from 5328 to 5331. The [original and corrected decisions](CORRECTED.csv) are included for every arm. Each affected cell changes by at most 1/768. The 3-hop suites were unaffected. The repair was made after observing outcomes and is disclosed separately from the preregistration.

## Joint WikiText and phase preservation

| Seed | A NLL | C NLL | C+G-NL NLL | Writes | Queries | Byte overrides | A exact | C exact | C+G-NL exact | R exact |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 24017 | 3.288232 | 1.614330 | 1.614330 | 164 | 0 | 0 | 0 | 256 | 256 | 192 |
| 24043 | 3.180230 | 1.615850 | 1.615850 | 47 | 0 | 0 | 0 | 256 | 256 | 0 |
| 24089 | 2.870898 | 1.619835 | 1.619835 | 236 | 0 | 0 | 0 | 256 | 256 | 64 |

NLL is mean next-byte cross-entropy in nats/byte across 64 seeded test windows of 8,192 bytes each. We count 447 spurious graph writes in ordinary prose and 0 false byte overrides across 1,572,864 scored positions, counting repeated window coverage. C+G-NL must beat A on every seed and lose at most 0.005 to C.

Phase uses all 256 initial-value and odd-stride combinations from two given bytes. Scores count entire greedy trajectories through x4096. A batch may stop once every trajectory has failed. All correct histories are in bytes 0–31, so a legal alphabetic operand cannot occur before the first error. Exact C+G-NL counts therefore reuse C rollouts. No graph-assisted phase gain is claimed. The registered minimum advantage was ten percentage points over each of A and R per seed.

## CUDA-graphed serving

![Scaling of throughput, peak memory and efficiency](SERVING_NL.svg)

Prefixes cycle across all four suites in the same order for each arm. Prefill of the first 8,191 bytes, graph capture and state reset are outside timing. Prefill batches use up to four rows, with a bulk neural parse and host graph construction for C+G-NL. Each replay processes the question boundary and 31 more positions. Captured work includes cached model updates, dense head, greedy selection and, for C+G-NL, word tags, event routing, table operations, byte injection and feedback. It includes both successful lookups and misses.

A has a full 8,223-position KV allocation. The C ring holds 44,032 bytes per row. Graph bytes below include mutable device state for clause processing, trend, pending payload and table. Immutable tensors and reset snapshots are also charged in peak live allocation. The captured code executes speculative tensor operations at each step and masks actions away from boundaries. Eager, warm and final replay streams match byte for byte. Results describe cached greedy decoding, with no end-to-end prefill latency claim.

| B | Arm | tok/s | Peak MiB | tok/J | NVML W | Graph B/row |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | A | 3,118.3 | 47.899 | 79.46 | 39.24 | 0 |
| 1 | C | 5,150.0 | 15.862 | 122.18 | 42.15 | 0 |
| 1 | C+G-NL | 2,215.2 | 23.353 | 70.00 | 31.64 | 10488 |
| 8 | A | 7,641.9 | 273.235 | 143.02 | 53.43 | 0 |
| 8 | C | 29,979.3 | 16.938 | 566.87 | 52.89 | 0 |
| 8 | C+G-NL | 14,702.0 | 24.614 | 357.44 | 41.13 | 10488 |
| 16 | A | 8,816.9 | 530.763 | 147.81 | 59.65 | 0 |
| 16 | C | 63,315.4 | 18.169 | 1,160.08 | 54.58 | 0 |
| 16 | C+G-NL | 29,700.2 | 26.060 | 659.99 | 45.00 | 10488 |
| 32 | A | 5,581.8 | 1045.817 | 77.92 | 71.64 | 0 |
| 32 | C | 127,303.4 | 20.630 | 2,256.59 | 56.41 | 0 |
| 32 | C+G-NL | 58,198.1 | 28.951 | 1,242.07 | 46.86 | 10488 |
| 64 | A | 5,676.6 | 2075.927 | 73.69 | 77.04 | 0 |
| 64 | C | 243,908.4 | 25.552 | 4,039.17 | 60.39 | 0 |
| 64 | C+G-NL | 112,489.6 | 34.731 | 2,263.24 | 49.70 | 10488 |
| 128 | A | 5,933.5 | 4136.161 | 75.12 | 78.99 | 0 |
| 128 | C | 417,536.8 | 35.411 | 6,284.66 | 66.44 | 0 |
| 128 | C+G-NL | 205,760.7 | 46.328 | 3,801.03 | 54.13 | 10488 |

Throughput and efficiency divide pooled tokens by summed active seconds or joules. Memory uses the arithmetic mean of the seed peaks. Ratios above one favor C+G-NL. Exact unrounded values for every batch and seed appear in [VERDICTS.json](VERDICTS.json).

| B | Seed | G/A tok/s | A/G peak | G/A tok/J |
| --- | --- | --- | --- | --- |
| 1 | 24017 | 0.743949× | 2.051123× | 0.633767× |
| 1 | 24043 | 0.714289× | 2.051123× | 0.890618× |
| 1 | 24089 | 0.674051× | 2.051123× | 1.210499× |
| 1 | pooled | 0.710390× | 2.051123× | 0.880988× |
| 128 | 24017 | 34.531975× | 89.280631× | 56.492626× |
| 128 | 24043 | 34.688662× | 89.280631× | 47.578341× |
| 128 | 24089 | 34.809778× | 89.280631× | 48.708996× |
| 128 | pooled | 34.677779× | 89.280631× | 50.600899× |

The additional streaming test compared 6,912 teacher-forced positions against bulk parsing, including 84 writes and 47 queries. Event and copied-byte mismatches totaled 0. On serving prompts, 0 initial copies differed from the long-prompt offline decisions. At B = 128, 334/384 generated answer prefixes were correct. Throughput counts every emitted byte, including errors. The B = 1 row contains one fixed prompt per seed.

## Measurement scope and audit

**Energy is GPU board power only, with no idle subtraction.** GPU 0 was an NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB class), PyTorch 2.15.0+cu132 and Triton 3.9.0. The GPU 0 pynvml thread requested 5 ms polls. Mean intervals per worker ranged from 5.394 to 6.952 ms. Poll frequency does not establish independent sensor refreshes. Active energy is trapezoidal integration of milliwatts over monotonic timestamps with measured endpoints and synchronization. Each serving cell ran for at least one accumulated active second. Power is joules divided by active seconds, J/token and tokens/J are reciprocal, and Wh equals joules/3,600. No CPU, system, cooling or wall power was measured.

[TRAIN.csv](TRAIN.csv) separates long Wiki updates, joint updates and auxiliary router fits. The joint token budget counts all 10,240 processed positions per step including padded positions. Router rates count sampled supervised word bytes with repetition. Their peak includes cached features. Only matched Wiki rows decide G1. [DECODE.csv](DECODE.csv) gives individual measurements. [WORKERS.csv](WORKERS.csv) separates active spans from full metered worker intervals including evaluation and setup after meter initialization. Across 17 completed workers, those intervals consumed 8.15108 board Wh.

Each worker passed the resource guard with a 12 GiB minimum, GPU idle check and 900-second timeout. CUDA device 0 was initialized before resets, final allocated CUDA bytes were zero and maximum post-exit nvidia-smi usage was 2 MiB. Pre-entry guard refusals retained in raw were D24017.1.log. A CPU smoke test with CUDA hidden exposed a missing left pad in the short-prefix online diagnostic. That was fixed before any serving worker entered. No previously completed GPU cell was rerun for performance selection.

The standard-library audit checks the original seal and correction, raw and per-worker source hashes, saved FP32 arrays, power integrals, cleanup, Wiki test windows, short episodes, English generation, edited pairs, independent FIFO execution, nulls, exact phase counts, stream equality, every derived table and all gates. [MUTATIONS.json](MUTATIONS.json) records 998 rejected corruptions or correctly flipped decision tests and zero survivors. Faults target individual validator inputs after hashing. They cover numerical consistency, structural checks and threshold behavior. They are not a proof against arbitrary falsification. The three isolated audit outputs share SHA-256 `243a7ed8198b7504fb067912f0823a0cef614ede9d877f604adb6110c2a5499e`.

The audit does not rerun CUDA, independently derive neural logits, reproduce raw NVML readings or authenticate the physical host. The training split is referenced by digest. A gzip copy of the pinned test text supports prompt replay. Only three seeds and one laptop were measured. No uncertainty interval or speed claim on another device follows from these data.

## Reproduction

In this directory, run the following CPU commands with Python 3.11 or newer.

```sh
python3 -I -B verify_audit.py
python3 -I -B mutations.py
python3 -I -B run_r4.py
sha256sum -c SHA256SUMS
```

To rebuild derived artifacts from the preserved receipts, use `python3 -I -B write_results.py`. To repeat measurements, copy the Python and shell sources, plans and seals to a fresh directory on a matching host with the pinned WikiText parquet files and guard installed. Keep the existing evidence separate.

```sh
mkdir -p weights raw r4
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B pin_text.py
./queue.sh W24017 W24043 W24089 J24017 J24043 J24089
./queue.sh E24017 E24043 E24089 N24017 N24043 N24089
./queue.sh D24017 D24043 D24089
./supplement_queue.sh X24043 X24089
```

The correction receipt pins this run’s original N files. A new independent campaign needs its own receipt chain. The live agent transcript and the checksum manifest itself are outside the manifest.
