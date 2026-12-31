# ASTRA-72 | SYMCANCEL-PROV-GRAPH

**PASS_CPU_READY_FOR_GPU** · Phase 1 only · 30 December 2026 (US Central)

The deterministic resolver reproduced **1,080 of 1,080** archived annotated answers. Gold edge actions yield **639/648** short, **213/216** Edit+Stress, **350/360** OOD, **70/72** at 512K and **72/72** DOC. Both bias operators had exactly zero residual over the rationals. All **78/78** source mutants were killed. Both programs produced byte-identical stdout and JSON in each of three interpreter modes.

The CPU run used `CUDA_VISIBLE_DEVICES=""` throughout. It never imported torch, torch.cuda or NVML, issued a device query, called nvidia-smi, opened a CUDA context or allocated GPU memory. The CPU scripts block accelerator imports. They used the local tokenizer, hashed the checkpoint files as ordinary files and ran a small synthetic NumPy projection. The device guard was syntax-checked and the CPU branch exercised. No GPU benchmark was started.

**Phase 2 remains unmeasured.** Model accuracy, draft acceptance, latency, actual NVML readings, allocator peaks, teardown and the joint gate verdict require the guarded run. The 3,189.11 MiB figure is historical ASTRA-70 serving memory. This study reuses pointer tapes and measures query-time memory. It makes no new live-ingest or flat-memory claim.

## Frozen evidence

| Check | Result |
| --- | --- |
| ASTRA-70 SHA256SUMS.txt | 43/43 passed · `5a863d840264ea3782ee2984da0eb5c78cb3edb60859dc5172d2ac1e63cc7a90` |
| ASTRA-70 PREREGISTRATION.json | `f0d4a013b7974e4767247ba05d1b60f5b500e8bf67c390c2ddadbdcf75144caf` |
| ASTRA-72 [preregistration](PREREGISTRATION_GPU72.json) | `92fd0b7ab8efb5fe9688aa7e183f953d0051a07ff6797d91d96eb7382cd5cd0c` |
| Frozen model | Qwen2.5-1.5B-Instruct BF16 · revision `989aa7980e4cf806f80c7fef2b1adb7bc71aa306` |
| Auxiliary weights / ingest NLI / fitted parameters | 0 B / 0 calls / 0 parameters |

The reader checks all 53 preregistered input paths, including the inherited 67 short tapes and 58 OOD pointers, and verifies regenerated DOC text and case identities before pairing each DOC pointer record with its clause. Each stream must match the archived BPE digest, parsed query, edge count and six-field graph digest. The 7,416 historical query rows and 72 frame rows join by key and arm. Phase 2 exports contemporary and archived answers side by side, including arm 4 (annotated). DOC retains its original clause-only and previous-context controls.

## Gold-action replay

| Population | Parsed correctly | Gold correct | Gold scrambled hits | Reachable edges |
| --- | ---: | ---: | ---: | ---: |
| T1 | 216/216 | 216/216 | 0 | 1,183 |
| T2 | 215/216 | 209/216 | 0 | 1,115 |
| T3 | 216/216 | 214/216 | 1 | 1,123 |
| **Short pooled** | **647/648** | **639/648** | **1** | **3,421** |
| Edit+Stress subset | 216/216 | 213/216 | 0 | 1,553 |
| OOD 16K | 71/72 | 71/72 | 0 | 179 |
| OOD 64K | 70/72 | 70/72 | 0 | 173 |
| OOD 128K | 71/72 | 71/72 | 0 | 179 |
| OOD 256K | 68/72 | 68/72 | 1 | 170 |
| OOD 512K | 70/72 | 70/72 | 0 | 175 |
| **OOD pooled** | **350/360** | **350/360** | **1** | **876** |
| DOC-FRAME-72 | 72/72 | 72/72 | 0 | 288 |

The ceiling is conditional on the frozen proposals, parsed reads and gold actions. All ten OOD losses occurred on misparsed reads, including both 512K misses. Of the nine short misses, one had a misparsed query and eight persisted even with a correct read. The [CPU receipt](VERIFICATION.json) lists every miss. A neural classifier can discard a unique binding fact, so 70/72 at 512K is a reference score, never guaranteed by symmetry.

For each clause that emitted a proposal the graph appends the original subject, relation, object, **end** offset, text and predecessor. No gate or semantic label runs during ingest. Query-time BFS follows every branch of the parsed relation sequence, deduplicates repeated edges and checks the historical 24-edge limit. The verifier reproduced the archived BFS and scrambled graph. It compared a second eager numeric ledger over all proposals with reachable-only replay at the midpoint and at the end of every stream. Reversing each suffix left the prefix edges, three indices and isolation flags unchanged. Prefix drift was **0/1,080**. Scrambling rotates both endpoints and textual mentions while keeping the query fixed. Chance hits remain possible.

Archive gold codes 0, 1 and {2,3} mean write, retract and ignore respectively. Starting at NONE, increasing offsets replace the holder, clear the role, or leave it unchanged. By induction the holder equals the last surviving write unless a later revocation cleared it. A missing hop stops the chain. The archived retraction clears the key. Object-targeted retraction is tested separately. The synthetic checks cover all 81 four-action sequences at five prefix lengths, branching, repeated keys, future edges, chains, targeted retraction, ties and nulls.

## Exact cancellation

For S1, number letters and actions from zero. Row r assigns action c to letter (c+r) mod 3. With log probabilities L, the centered score is

```text
S(c) = sum_r [L(r,(c+r) mod 3) - sum_j L(r,j)/3] / 3.
```

A row-wide additive constant, including the log normalizer, drops out on centering. Every action visits every letter once, so its additive letter contribution is exactly (bA+bB+bC)/3 minus the same mean. The [verifier](src/verify_symcancel72.py) uses Fraction arithmetic to check all 27 linear coefficients and the three bias basis vectors. Linearity extends zero on those vectors to every rational triple.

For S2 let d(o,l) be log P(A) minus log P(B) for order bit o and label-swap bit l. The score for the first input edge is

```text
Delta = [d(0,0) - d(0,1) - d(1,0) + d(1,1)] / 4.
```

A fixed letter difference has the same sign in every raw margin. A fixed position difference changes sign only with the label bit. Each has exactly zero signed sum. Swapping the edges exchanges the first and last two rows, negating Delta. The verifier checks all eight input coefficients, all four bias columns and 41 rational trials with signals, large biases and row shifts. It also checks the signal magnitude. At exactly zero, the smaller immutable edge wins regardless of input order.

The proof covers additive main effects. Content-dependent interactions can survive it. The GPU path computes FP32 logits and FP64 log probabilities and reduces those stored numbers as exact rational values. The proof does not remove rounding already present in the neural computation.

## Locked prompts and comparisons

[PREREGISTRATION_GPU72.json](PREREGISTRATION_GPU72.json) stores the exact templates, newlines, permutations, model files, scoring protocol, source hashes, CPU receipts, schedule and gate definitions. Letters A, B and C are distinct single tokens 32, 33 and 34. Both templates end with a newline after the assistant header. The fixed S1 mapping renders as follows.

```text
<|im_start|>system
Classify the entry. Context may mark its status. Reply with one letter.<|im_end|>
<|im_start|>user
Context: {prev}
Entry: {text}
A. Fact, appointment or correction
B. Revocation, cancellation or removal
C. Nonbinding draft, denial, speculation, fiction, hearsay or unverified quote<|im_end|>
<|im_start|>assistant
```

The S2 template presents each entry together with its predecessor.

```text
<|im_start|>system
Which entry establishes the official current appointment? Use each entry's own context. Ignore unapproved drafts, fiction and unverified claims. Reply with its letter.<|im_end|>
<|im_start|>user
{first}
{second}<|im_end|>
<|im_start|>assistant
```

Each block renders as `{letter}. Context: {prev}` followed by a newline and `Entry: {text}`. The labels change independently of presentation order. No exemplars, learned thresholds, calibration or prompt search are used.

- **Isolation.** A predecessor can be a separate candidate. The original graph stays intact. A host-side set records offsets immediately following another proposal. The prompt uses a dash for such predecessors or missing context. This suppresses 1,393 of 3,421 short predecessors, including 1,112 with a same-key competitor. It suppresses zero DOC and OOD predecessors.
- **S1 and unbalanced.** The fixed arm uses only the identity row of the same scored orbit. S1 averages the three rows. Both resolve the same keys in token order. Tied action scores use write, retract, ignore priority. Phase 2 reports paired gains, losses and net change.
- **S2 and reversal.** S2 shares S1 singleton decisions and resolves the unique competing DOC key by the four-row contrast. BFS identifies that key without the true parent. Both original and reversed presentations run independent forwards for all 72 documents in 36 pairs. The frame, clause and offset stay together. S1 swaps the batch presentation of isolated observations while preserving time. S2 exchanges the two input blocks. Final and isolated outcomes are checked separately. Exchanging frames across matched documents is a different intervention.
- **S3.** Only two writes with identical key and offset trigger the contrast. No sealed stream has such a tie. S3 therefore shares S1 outputs on this grid. The tie path runs on synthetic data only.

## CPU dry run and time budget

| Work | Queries | C3 rows | C3 batches | Pair rows | Pair batches | Prompt tokens |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| T1–T3 | 648 | 10,263 | 1,099 | 0 | 0 | 986,580 |
| OOD | 360 | 2,628 | 350 | 0 | 0 | 270,051 |
| DOC original | 72 | 864 | 96 | 288 | 72 | 111,478 |
| DOC reversed | 72 | 864 | 96 | 288 | 72 | 111,478 |
| Scrambled | 1,080 | 525 | 164 | 0 | 0 | 53,787 |
| **Total** | **2,232** | **15,144** | **1,805** | **576** | **144** | **1,533,374** |

The [dry run](DRY_RUN.json) produced **4,680 output rows**, **15,720 scored prompts**, **1,949 forward batches** and **1,927,872 padded tokens**. The GPU worker adds one discarded three-prompt warmup. Fixed and S3 reuse observations. There is no cross-query batching or cached answer reuse. Within-query batches hold up to 12 rows, right-padded to 120 or 192 tokens. The last real hidden state feeds the tied output projection. The shared projection code traverses 18 blocks of 8,192 vocabulary rows plus 4,480 final rows. Three synthetic hidden vectors and all 151,936 vocabulary entries matched an independent scalar log-sum-exp reference within 1e-11. The CPU run also verified the historical meter's numerical integration, simulated the polling cutoff, tested 21 gate boundaries and regenerated the entire mock trace and CSV. It did not import the GPU backend.

**Planning estimate for the RTX 3080 Laptop GPU — roughly 5–10 minutes.** ASTRA-70 reported roughly 7,733–8,007 tokens/s for live ingest in its SCALING_512K.csv. Assuming 5,000–8,000 padded tokens/s here gives 241–386 seconds of compute. Allow another 60–180 seconds for fixture reconstruction twice, model load and fingerprinting, projection and dispatch overhead, audit and teardown. This is a workload estimate. The prior ingest path used a different layer count and batch shape. The 512K grid alone has 63,000 padded S1 tokens over 72 queries, so meeting the latency gate requires more than 5,833 padded tokens/s including overhead.

## Mutations and reproducibility

The mutation driver compiles one changed source site per mutant in memory. It runs the original tests first and rejects duplicate edits, syntax failures and unexpected exceptions. Archived files are never patched.

| Mutants | Killed / total |
| --- | ---: |
| Cyclic algebra | 14/14 |
| Order and letter contrast | 11/11 |
| State and path replay | 20/20 |
| Graph, causality and scramble | 18/18 |
| Prompt mapping and arm isolation | 10/10 |
| Archive integrity | 5/5 |
| **Total** | **78/78, 0 survivors** |

All seven Python sources compiled with zero bare asserts. The shell wrapper passed bash syntax validation. [MUTATIONS.json](MUTATIONS.json) identifies each change and rejecting check. [R4_PARITY.json](R4_PARITY.json) records the full digests.

| CPython 3.12 flags | Verify RC / stderr bytes | Mutate RC / stderr bytes | Stdout and JSON |
| --- | ---: | ---: | --- |
| `-I -B` | 0 / 0 | 0 / 0 | reference |
| `-I -O -B` | 0 / 0 | 0 / 0 | identical |
| `-I -B -W error` | 0 / 0 | 0 / 0 | identical |

## Phase 2 decision

All four gates must pass together.

| Gate | Decision rule |
| --- | --- |
| KG-1 | Exact zero rational residual, all mutants killed, both parity triples, no prefix drift, zero extra weights and matching frozen model fingerprints. |
| KG-2 | One of S1 or S2 must jointly achieve at least 50/72 full DOC answers, at most 7/72 isolated draft acceptances and at least 22/36 correctly flipped pairs. Both arms require zero full and isolated order inconsistencies. |
| KG-3 | S1 exceeds 500 and 466 on 648 short queries, exceeds 162 on the 216 edit_stress rows, and reaches at least 68/72 at 512K. Maximum allocated S1 query bytes must be identical at all five OOD lengths and at most 3,300 MiB, with zero OOMs. |
| KG-4 | S1 scrambled short hits at most 2/648. Mean elapsed S1 query time across all 72 at 512K below 150 ms. Zero allocated and reserved bytes at exit, successful worker and less than 50 MiB on device after exit. |

The DOC reference of 32/72 is the historical clause-only full score. The 31/72 draft selections were isolated previous-context choices. The 3/36 correct flips were end-to-end. A correct flip requires both answers in the pair to be correct and different. S1 counts any draft classified as a write, even if overwritten. S2 counts choosing the draft. The output also reports final isolated draft selections for direct historical comparison.

## Reproduction and seal

From the ASTRA-72 directory the following commands use the CPU path.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 RAYON_NUM_THREADS=2
py="$HOME/.venvs/aletheia-gpu/bin/python3"
sha256sum -c SHA256SUMS.txt
sha256sum -c PREREGISTRATION_GPU72.sha256
"$py" -I -B src/register72.py
"$py" -I -B src/parity72.py
src/guard72.sh --dry-run
```

**Only once GPU 0 is free and Phase 2 is authorized**, launch from the same directory.

```bash
src/guard72.sh --gpu
```

The wrapper verifies the seal, requires the host's heavy-model lock, 10 GiB host headroom and an idle GPU, and enforces a 3,600-second timeout. The worker verifies the offline checkpoint and takes 5 ms nominal board-only NVML samples. Board energy includes other board activity. Timestamps determine trapezoid areas. The parent polls after the worker exits while still under the guard. A fresh `phase2/` directory prevents rerunning over an opened test. Its records include query rows, observations, NVML data, the worker log, teardown, summary, verdict and a separate checksum manifest. Before issuing a verdict the parent replays the recorded scores and spans on CPU. This can validate the recorded arithmetic and decisions, but cannot authenticate physical sensors or reproduce the neural forwards from selected logits.

[SHA256SUMS.txt](SHA256SUMS.txt) covers the brief, eight source files including the wrapper, four CPU receipts, preregistration, lock and this report. It excludes itself, the externally updated session log and future Phase 2 outputs. The seals are local SHA-256 consistency checks. Neither historical study was modified.
