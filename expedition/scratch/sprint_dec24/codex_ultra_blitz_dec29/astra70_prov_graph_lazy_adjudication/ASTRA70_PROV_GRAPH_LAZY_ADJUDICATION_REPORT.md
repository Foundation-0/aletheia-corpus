# ASTRA-70 | Append-only provenance and query-time adjudication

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
