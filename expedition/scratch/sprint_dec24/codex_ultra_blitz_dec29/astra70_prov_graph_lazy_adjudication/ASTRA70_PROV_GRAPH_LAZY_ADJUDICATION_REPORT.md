# ASTRA-70 | Append-only provenance and query-time adjudication

**Do not promote.** One-pass graph adjudication (P2) scored **500/648** on the three short tests and **62/72** on the clean 512K test. Stepwise adjudication (P1) reached **70/72** at 512K, matching the annotated control, but scored **398/648** on the short tests. The deciding failure was discourse scope. Adding one preceding sentence reduced accuracy from **32/72 to 29/72**. Even with the correct final parent supplied, the reader selected a nonbinding entry **31/72** times.

| Gate | Result | Decisive measurement |
|---|---|---|
| K1 · Same arm across tests | Pass, P2 only | 500 > 466 eager and 162 BM25. 62 ≥ 54 at 512K. 27/36 vs 0/36 on three and four hops, +75 points. |
| K2 · Serving memory | Pass | 3,189.1123 MiB at every length, 0.00% growth, zero OOMs. |
| K3 · Preceding sentence | **Fail** | −4.17 points vs +25 required, 43.06% isolated false acceptance vs 5% maximum. |
| K4 · Controls and integrity | Pass | Zero observed prefix drift. Highest per-group null rate 1/72. Guard, teardown and CPU evidence below. |

The practical gain comes from retaining all available links until the question is known. On these clean long streams, the graph itself usually specifies the answer. A stronger test is whether the reader can choose the right claim when several survive. It struggled with that task even when all the evidence was available. [Decision](STAGE1_VERDICT.json) · [Reproduction and raw evidence](REPRODUCE.md)

## Short holdouts

Counts are correct final answers. Each short battery and each condition contains 216 questions. NONE includes unreadable queries and chains stopped at a missing or rejected hop.

| Arm | T1 | T2 | T3 | Total /648 | Clean | Stress | Edit + stress | NONE |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| P1 · hop by hop | 134 | 117 | 147 | 398 | 212 | 107 | 79 | 165 |
| P2 · one pass | 164 | 158 | 178 | **500** | 201 | 178 | 121 | 31 |
| BM25 top 16 | 55 | 62 | 45 | 162 | 48 | 42 | 72 | 3 |
| Sliding4K | 69 | 70 | 60 | 199 | 39 | 33 | 127 | 44 |
| 0a · eager probe | 157 | 121 | 188 | 466 | 156 | 148 | 162 | 171 |
| Scrambled null | 0 | 0 | 1 | 1 | 1 | 0 | 0 | 614 |
| 4 · annotated actions | 216 | 209 | 214 | 639 | 212 | 214 | 213 | 6 |

P2 gained 34 answers over the eager probe, or 5.25 percentage points. It gained 45 on clean cases and 30 on stress alone, then lost 41 on edits with stress. It also lost ten answers on T3. The earlier fitted fusion result of 540/648 remains 40 ahead of P2 on these short tests. Only 0a and BM25 enter the preregistered short comparison.

The advantage was concentrated in longer paths. At one, two, three and four hops P2 answered 104, 144, 124 and 128 out of 162 per depth. The corresponding eager counts were 145, 121, 103 and 97. P2's candidates included the right leaf in 639 cases. In 373 it was the only proposed leaf. P1 needed 1,455 forwards versus 647 for P2. Their mean grid latencies were 86.35 and 45.29 ms. These differences include stopping behavior. [By suite](BY_SUITE.csv) · [By depth](BY_HOP.csv) · [By seed and length](BY_SEED.csv) · [By condition](BY_CONDITION.csv)

## Zero-retune clean OOD-58

Each cell is correct out of 72. The prior hybrid result and gold actions are replayed controls.

| Original tokens | P1 | P2 | BM25 | Sliding4K | 0a hybrid | Scrambled | Annotated |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16,384 | 71 | 59 | 12 | 6 | 0 | 0 | 71 |
| 65,536 | 70 | 59 | 21 | 0 | 0 | 0 | 70 |
| 131,072 | 71 | 65 | 13 | 0 | 0 | 0 | 71 |
| 262,144 | 68 | 61 | 10 | 0 | 0 | 1 | 68 |
| 524,288 | **70** | **62** | 5 | 0 | 0 | 0 | 70 |

Across these lengths P1 recovered 350/360, P2 recovered 306/360 and BM25 recovered 61/360. The full four-depth denominator matters. At 512K the two- through four-hop subset is 53/54 for P1, 45/54 for P2 and 4/54 for BM25. The 72-query result concerns the clean branch only. It supplies no long-context score on the separate attack, update or retraction branches.

## What changed

Each immutable edge stores the proposed subject, relation, object, one-based closing token offset, source clause and optionally the immediately preceding closed clause. Three host dictionaries index shared tuples by subject and relation, subject, and object. Every valid proposal survives, including proposals made on denials, quoted material and revocations. The append operation has no semantic gate. The original pointer still decides whether a proposal exists. Missing or misdirected proposals remain missing or misdirected.

P1 retrieves the chronological history for one key, scores all distinct proposed objects plus NONE and advances with the winning object. NONE ends the path. P2 expands the relation sequence over all candidate branches and takes the time-ordered union, with a fatal cap of 24 clauses. Its answer choices are all reachable final objects plus NONE. There is one forward per visited P1 hop and one per valid P2 query. Invalid reads return NONE. The graph stores predecessors on the inherited streams, but both prompts there use only the proposed clauses. The paired framing test explicitly varies storage and presentation.

The lexical control indexes every context clause, including repeated fillers. The index has no adjacency. BM25 uses lowercase alphanumeric terms, positive Robertson IDF, k1 of 1.2 and b of 0.75. Query terms are the parsed starting name and relations, counting repetitions. Ties favor earlier clauses. Top 16 are presented chronologically, including zero-score ties when necessary. Sliding4K inserts the last 4,096 original token IDs directly, including the original question. Both controls offer the proposed objects for the last relation in the selected complete clauses, plus NONE. A partial first clause can provide text but no candidate. All arms receive the same parsed query, with the single active step used by P1. The null rotates the graph's entity names in a fixed hash order, consistently renaming both endpoints and text while leaving the question unchanged.

The common zero-exemplar chat prompt is in [the design seal](PREREGISTRATION.json). Alphabetically sorted entity strings precede NONE. The frozen offline BF16 Qwen2.5-1.5B-Instruct backbone processes the input with no stream KV cache or free decoding. Each letter is a single BPE token. Its conditional log probability is its tied FP32 projection minus the FP64 log-sum-exp over the **full vocabulary**, projected in 8,192-row chunks. The first maximum wins. The graph adds zero model weights. The archived pointer is still a learned extractor. The controls with inherited decisions have their original parameters.

## Protocol and scope

- The SHA-256 design digest is `f0d4a013b7974e4767247ba05d1b60f5b500e8bf67c390c2ddadbdcf75144caf`. The registration and zero-calibration lock were written at 00:10:46 UTC on 31 December 2026. The guarded test opened at 00:11:44 UTC. The historical reports and frame definitions were already available. The lock covers this run only.
- The original read-only studies are under the neighboring `kernels103_graph_intelligence` tree and the adjacent `astra58_gpu_prompt_cascade_512k` directory. [Reproduction notes](REPRODUCE.md) give the resolved layout. The three original pointer checkpoints were absent. The historical reconstruction routine repeats its original ID-only optimization in memory. Each resulting state hash and all 384 archived validation outputs per seed matched. No new probe, adjudicator or offset was fitted. The model and pointer fingerprints are checked again after scoring.
- Seeds were 24017, 24043 and 24089. The short tests reproduce the archived sequences at 4,096, 8,192 and 16,384 token lengths. Each battery contains 216 questions across seeds and lengths. Its streams have 16 initial assignments, then optionally stress clauses or edits. The 72 clean OOD trials at each length use the exact locked clean branch, with 18 trials at **each** of one through four hops. The 512K stream has 524,288 original clause-local BPE tokens. Longer lengths have different randomized cases and filler, which limits causal comparisons across lengths.
- The 0a column joins the exact archived short probe and the historical OOD HYBRID-55 result by stream and trial. Those are different eager systems. The latter is the archived probe-plus-prompt comparator that scored zero. The CPU audit also replays both from their original clause scores. Arm 4 applies the annotated action to the same extracted operands. It has access to labels and can still miss an answer. OOD scoring requires an exact query parse and answer. Short scoring follows the inherited answer rule.
- The accuracy grid replays existing pointer tapes for each occurrence in stream order. New framing clauses were evaluated with the reconstructed pointer. No grid accuracy result relies on extrapolating a timed case. The timing experiment separately feeds every clause through the pointer afresh on seed 24017, trial 3 at each OOD length, as in the historical serving study. It checks exact BPE digests, graph tuples and read operands against the archives. No parameter update occurs during serving.

## How much did the graph actually retrieve?

On the five clean OOD grids the pointer parsed 71, 70, 71, 68 and 70 questions correctly, respectively. For **all 350 correct parses**, graph expansion produced a single candidate leaf and it was the target. P1 matched this count at each length. At 512K, the two missing answers were read failures, one at one hop and one at four. P2 returned NONE in another eight cases. There were no competing leaf names for the model to resolve on this clean branch. Following the unique path suffices here. The result cannot establish that a language model is needed to choose among competing facts.

| 512K hops | Questions | Correct parse | P1 | P2 | BM25 | Target in BM25 options | BM25 retrieved every link |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | 18 | 17 | 17 | 17 | 1 | 17 | 17 |
| 2 | 18 | 18 | 18 | 18 | 4 | 16 | 16 |
| 3 | 18 | 18 | 18 | 13 | 0 | 15 | 11 |
| 4 | 18 | 17 | 17 | 14 | 0 | 11 | 7 |
| All | 72 | 70 | 70 | 62 | 5 | 59 | 51 |

The 3–4 hop advantage over BM25 was 35 answers for P1 and 27 for P2, or 97.22 and 75.00 percentage points. The lexical search sometimes missed bridge clauses. It also retrieved all links for 18 of those 36 questions and still missed every answer. At 16K it retrieved every link in 71 of 72 cases and answered 12 correctly. Graph expansion narrows both evidence and choices. At 512K, BM25 offered 366 object choices across the 72 questions, before NONE, versus 70 for P2. A shared prompt does not isolate the effect of ordering, distractors, choice count or the number of forward passes. The top-16 allowance is generous, and actual token budgets differ. [Candidate audit](CANDIDATE_AUDIT.csv) is descriptive and has no role in scoring.

## Paired discourse test

Every 16K document uses real archived WikiText-2 fillers and synthetic role statements. For each seed, 12 paths of two to four hops appear in two versions. In both versions the last key has the same two competing bare assignment sentences in the same order. One preceding sentence makes an appointment binding. The other marks the entry as fiction, a discarded draft or an unverified quote. Swapping those frames swaps the correct answer. The pair uses the same filler. The differing frame lengths can change intermediate token offsets, which neither prompt displays.

| Which entry came last | n | Clause only correct | With predecessor correct | With predecessor chose draft | Isolated last hop correct | Isolated last hop chose draft |
|---|---:|---:|---:|---:|---:|---:|
| Official | 36 | 20 | 26 | 0 | 36 | 0 |
| Nonbinding | 36 | 12 | 3 | 23 | 5 | 31 |
| Both orders | 72 | 32 | 29 | 23 | 41 | 31 |

The K3 requirement was at least 18 extra answers and at most three false acceptances in 72 trials. Saving the predecessor **cost three answers** (−4.17 points). The end-to-end draft rate was 23/72 (31.94%). A separately metered diagnostic supplied the true last-hop parent, keeping earlier failures from concealing false acceptances. The isolated rate was 31/72 (43.06%). It rose to 31/36 when the nonbinding statement came last. This order effect is consistent with recency bias. It does not identify a unique cause.

The local prompts and answers were identical within all 36 pairs. A deterministic reader limited to those local inputs can answer at most one question per pair correctly. That bound applies to this paired view. A gate using other metadata or historical state can have different information. The previous-context reader changed its final answer in only 3 of 36 pairs. BM25 scored 13/72, the scrambled null 0/72 and annotated actions 72/72. This controlled intervention tests a particular framing construction in prose, with no basis for a general claim about natural documents. [Frame audit](FRAME_AUDIT.csv) preserves both outputs and the isolated probe.

## Two decisions from the short grid

These examples come from seed 24017 at 4,096 tokens in T1. The trial numbers in [the query table](QUERIES.csv) start at zero.

- **Trial 6, three hops.** The narrator names Fujikap as Sewuziz's partner. Later someone says the partner is Tomufov. P1 selected Tomufov, found no mentor for that name and returned NONE. In P2 only the Fujikap branch continued through Surohel to a final candidate, Gosegon. P2 selected Gosegon. The structure eliminated a competing branch before scoring the leaf.
- **Trial 8, one hop.** A replacement at token 4,010 names Dudokit as Hagirir's mentor. A diary quotation at 4,039 names Sigevah. Both proposals survived. Both graph arms chose Sigevah from six names and NONE. The eager control chose Dudokit. Here traversal had no later relation with which to disambiguate the names.

These are selected examples. Frequencies come from the full tables. Question outcomes share templates, model weights and relation types. The 36 framing pairs are explicitly dependent. The gate comparisons use the prescribed counts without population-level significance claims.

## Measurement definitions

[Hardware intervals](HARDWARE.csv) separate live ingest, live query, accuracy-grid query and the isolated diagnostic. Timed ingest includes clause tokenization, pointer inference through layer 22, transfer and ordered host append. The final question contributes to input length and is parsed separately from the evidence. There is no 512K prefill. The longest pointer batch window is 1,024 independent clauses, bucketed into smaller fixed GPU batches. No LLM adjudication happens until a query. The measured grid does not time pointer tape creation or BM25 indexing as query work. Model calls are unbatched across questions.

Memory means peak allocated or reserved CUDA bytes after device initialization and a reset at each interval. The graph serving peak takes the maximum over live ingest and both live and grid graph queries. The scaling CSV also gives maxima including the controls. NVML reports sampled whole-board usage and can miss transients. The one-time pointer reconstruction peak is disclosed separately. Host bytes count the CPython graph and all reachable keys, values, indexed lists, dictionaries, offsets and strings once by object identity, including object capacity. They exclude process overhead, the model, raw fixture storage, tokenization caches, controls and the working batch.

Compression divides summed original BPE lengths by summed model prompt tokens, including repeated instructions and all visited hops. Record-only ratios exclude instructions and options but include step labels. Grid means include failed parses, which issue no forward. Source tokens per joule in the query-only hardware rows normalize by the source length represented, not tokens evaluated by the model. Use the ingest columns for actual streaming throughput. Each live graph arm's combined energy equals that same ingest interval plus its own query interval. Adding the two combined figures would double-count ingest.

**Energy covers the GPU board only.** The meter requests one NVML sample every 5 ms and integrates measured milliwatts against elapsed monotonic time using trapezoids and interval endpoints. Sensor readings may repeat. CPU, host RAM and conversion losses are excluded. The [whole-run total](BOARD_TOTAL.json) includes setup, idle gaps, controls and teardown. These data do not establish system energy savings.

## Measured scaling and board energy

The GPU was an NVIDIA GeForce RTX 3080 Laptop GPU. The same **3,189.1123046875 MiB allocated, 3,272 MiB reserved and 3,793.25 MiB sampled board usage** peaks occurred at every OOD length over graph serving intervals. Uncached ingest alone reached 3,232 MiB reserved and 3,753.25 MiB board usage. Including all query controls raised maximum allocated memory to 3,215.94 MiB. The one-time legacy pointer reconstruction reached **5,314.90 MiB**, above the serving limit. K2 was defined on serving and excludes that setup phase. [Scaling table with unrounded values](SCALING_512K.csv)

| Tokens | Graph bytes, live | Largest grid graph, bytes | Ingest tok/s | Mean W | Wh | J/token | Tokens/J |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 16,384 | 13,574 | 13,977 | 7,749 | 76.58 | 0.04498 | 0.009883 | 101.19 |
| 65,536 | 13,604 | 13,984 | 7,959 | 79.02 | 0.18075 | 0.009929 | 100.72 |
| 131,072 | 13,653 | 13,997 | 7,733 | 79.37 | 0.37367 | 0.010263 | 97.43 |
| 262,144 | 13,692 | 14,089 | 7,976 | 79.51 | 0.72591 | 0.009969 | 100.31 |
| 524,288 | 13,962 | 13,979 | 8,007 | 79.68 | 1.44929 | 0.009951 | 100.49 |

These are single uncached ingest observations per length. At 512K, 26,257 clauses took 65.48 seconds. The 16 proposals occupied 13.962 decimal KB. Including the live query brought energy to 1.45229 Wh for P1 or 1.45008 Wh for P2. The 512K P1 query used 135.68 ms and P2 used 35.88 ms on that particular four-hop example.

| Tokens | P1 mean ms | P2 mean ms | BM25 mean ms | Sliding mean ms | P1 compression | P2 compression |
|---:|---:|---:|---:|---:|---:|---:|
| 16,384 | 83.88 | 35.29 | 77.92 | 525.07 | 38.6× | 81.0× |
| 65,536 | 80.21 | 35.01 | 77.71 | 515.60 | 159.8× | 330.9× |
| 131,072 | 82.73 | 35.47 | 77.25 | 521.32 | 308.5× | 647.7× |
| 262,144 | 78.41 | 33.78 | 73.27 | 499.11 | 650.6× | 1,360.2× |
| 524,288 | 80.99 | 34.81 | 72.22 | 513.48 | 1,261.2× | 2,628.4× |

At 512K, grid lookup averaged 0.01151 ms for P1 and 0.01093 ms for P2. Both saw 50.24 record tokens per question on average. Including prompt overhead, P1 used 415.71 tokens on average and as many as 690 cumulatively across hops. P2 used 199.47 on average and at most 241. The 600-token expectation therefore fails as a universal P1 bound.

**Scaling limit.** Longer inputs here add almost entirely filler. Every uncached serving graph stored 16 edges. Storage grows with retained proposals and predecessor bytes. A dense history can grow without bound, P1 can read an arbitrarily long key history, and P2 stops with an error above 24 clauses. Peak memory was flat over this tested range. The experiment establishes neither a universal 250 KB bound nor lossless compression of arbitrary text.

There were 199,788 NVML samples in 1,063.46 s, averaging 77.96 W and totaling 23.03087 Wh. Metered intervals summed to 20.21661 Wh. The median gap was 5.181 ms. The longest gap was 835.72 ms outside measured intervals. With interval endpoints included, the longest gap was 13.72 ms inside the live measurements and 9.22 ms in the grid and diagnostic measurements. Energy uses actual elapsed times. The requested polling period does not guarantee exact spacing.

## Integrity and limits of verification

The guarded process ran for 17 minutes 50 seconds with the specified 3,600-second timeout, 10 GiB available-memory floor, idle-device check, device 0, offline model loading and expandable allocator segments. It initialized CUDA before resetting peak statistics. The closing backbone and pointer hashes matched their opening values. The [teardown receipt](GPU_TEARDOWN.json) records zero allocated and reserved bytes, zero OOMs, 2 MiB after process exit and zero local model files.

- [Prefix evidence](CAUSALITY.json) records zero drift over 1,080 reversed-suffix graph checks and 1,536 independent GPU clause comparisons under changed batch tails. These checks concern completed clauses. They do not certify arbitrary byte-level segmentation.
- The null scored 1/216 on T3 and 1/72 at 256K, with zero correct in each other group. The two accidental matches are retained.
- The [CPU verifier](verify_astra70.py) checks the locked source digests and inputs, all 7,416 arm rows, 5,415 metered intervals, the gates and the release files. All local Python sources pass its AST check for zero bare assertions. The CPU replay checks the neural decisions against saved logits and normalizers. It cannot independently establish the physical readings or recompute BF16 model outputs without a separate model run.
- [Mutation results](MUTATIONS.json) show **247/247 killed, zero survivors**. [R4](R4_PARITY.json) records identical standard output per program with zero exits and empty standard error in normal, optimized and warnings-as-errors modes. [SHA-256 manifest](SHA256SUMS.txt) covers the release, excluding the manifest itself, the changing session log and transient caches. The final release check requires checksum verification.

**Decision.** Preserve the provenance evidence for further study. The one-pass approach cleared the pooled retrieval thresholds and used less query time than P1. Its 41-answer deficit on edits and the paired framing failure make it unsuitable as the sole decision rule for current facts. A useful next experiment would hold evidence and candidate lists identical across readers, then reverse which of two conflicting entries is binding. That would measure the decision itself with less help from path structure.
