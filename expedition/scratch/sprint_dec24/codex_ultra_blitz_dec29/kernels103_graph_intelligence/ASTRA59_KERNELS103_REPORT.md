# ASTRA-59 • Where a relation is lost before a graph can use it

**CPU result.** The independent #102 reader got 24/72 clean answers at 16,384 subword tokens. Giving it the annotated decisions still yielded 24/72. Giving it the annotated operands while retaining the locked decisions yielded 67/72. Among 48 first misses, **42 clauses emitted nothing and six emitted a read**. The gate had authorised 44 of these facts. Every one of the 648 complete triples emitted on the 1,152 clean fact positions was correct.

The immediate test is whether a reader can recover absent triples while preserving its ability to decline a proposed change. A later experiment found that even near-perfect copying can feed a gate which blocks the required links. A subsequent probe-free experiment found that a low false-write rate can conceal destructive retractions.

**Handoff.** [Run card and preregistration](stage1_harness/PROTOCOL.md) · [CPU evidence](stage1_harness/fixtures/) · [Peer response](KERNELS_103_RESPONSE_DRAFT.md). This work ran with CUDA hidden and used no GPU execution, device query or live power measurement. The accelerator experiment has not run. No weights ship. The peer response remains local.

## 1. Reconstructing the failure

### What is frozen

The [issue](RAW_KERNELS_103.md), [digest](KERNELS_103_DIGEST.md) and [interposition record](INTERPOSE_HITS.json) are the supplied snapshot, with zero comments. The raw Markdown SHA-256 is `6b4ce7ecdea8c6359e3187acc8afb9eaafc287607ded5b36509c8db2b5276198`. The numeric claims below use the local studies. No clone was needed.

The local #102 release is [ASTRA-47](../astra47_gpu_pretrained_graph_epigate_256k/ASTRA47_GPU_REPORT.md). Its independent grid begins at 16,384 BPE tokens. The 4K timing row is a different workload. The 533/576 stressed result at 256 KiB used the historical extractor. The independent learned reader got 15/72 at 262,144 BPE tokens. Different units, streams and extractors preclude interpreting their difference as an effect of tokenisation.

I used all three seeds, all 24 trials per seed and all five branches at the shortest independent length. Each has 16 original facts, intervening WikiText, one to four links and a terminal question. Text lengths are 72,750 to 75,619 bytes after newline joining. The text pins, per-clause lengths, locked head hashes, event fields and recorded answer flags are preserved in [the fixture release](stage1_harness/fixtures/source.json). New arms always see raw bytes, including on these longer byte strings.

- `import_102.py:37` checks the source inventory and the three original head files against the lock. It reconstructs the original episode order and requires the original SHA-256 and token total. It imports the study's standard-library generator only during rebuilding.
- `benchmark_gen.py:55` expands the sealed archive into text, labels and frozen outputs. When a non-question emitted a read, there was no write-capable triple. The replay keeps the gate even on missing operands, which matters when replacing operands. The separate raw census distinguishes an empty output from a read.
- `audit_102_heads.py:18` reloads the original heads on CPU against saved features. The [receipt](stage1_harness/fixtures/heads_cpu.json) has 1,920/1,920 identical gate decisions and identical top tags at all 48 × 24 sampled pointer positions. Maximum absolute score discrepancy was under 0.000010. This is numerical parity on saved features. The full pretrained backbone was not rerun.
- `diagnostic_replay.py:150` reproduces **360/360 archived answers and correctness flags**. The historical comparison uses the original gate bits and decoded operands. Confidence is immaterial here because the table never fills. It is a semantic replay, without a claim of reproducing packed GPU slot bytes.

### The 2×2 intervention

Each row uses the same ordered text. An operand substitution includes the terminal query. All 360 original query tuples were correct. The action axis covers both writes and retractions. No scores are refitted. The two mixed cells are controlled interventions, and only the original pair measures the archived reader.

| Operands | Decisions | Clean | Fixed false update | Varied false update | Retract | Overwrite | Total /360 | Intact /360 |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Actual | Locked | 24 | 24 | 21 | 23 | 29 | **121** | **111** |
| Actual | Annotated | 24 | 24 | 24 | 34 | 29 | 135 | 120 |
| Annotated | Locked | 67 | 67 | 54 | 52 | 67 | 307 | 303 |
| Annotated | Annotated | 72 | 72 | 72 | 72 | 72 | 360 | 360 |

Each branch is out of 72. Every row with annotations is tagged `ORACLE_CEILING_ONLY`. See [exact counts](stage1_harness/fixtures/replay102.json). The raw answer rule for deletion requires a successful live deletion and an empty answer. In ten of 23 credited deletions an earlier link was also broken. The stricter rule checks every earlier edge and the expected final absence. It gives 13/72 on that branch. Both scores must improve.

The all-branch effects relative to 121 hits are +186 from operands alone and +14 from actions alone. The residual interaction is 360 − 307 − 135 + 121 = **39 hits**. On clean data it is five. Fixing one side can expose a previously invisible error on the other. These are paired counts, with shared prefixes and repeated facts. They are neither independent trials nor additive estimates of causal contributions in a retrained network.

**Higher-order residuals.** The mixed difference varies with the operation. It is 5 on clean chains, 5 on fixed attacks, 15 on varied attacks, 9 on deletions and 5 on overwrites. For example the varied contrast is 72 − 54 − 24 + 21. Relative to clean, the extra interaction on varied attacks is ten answers. Replacing the operands may turn an otherwise inert bad decision into a destructive edit. This motivates reporting the interaction by branch instead of inferring a universal error budget from the clean split.

For a future feedback rerun, let Y(b,d,f) be paired hits with binary operand, decision and feedback interventions. Compare the two mixed differences across f. That third difference tests whether feedback changes the complementarity between binding and authorisation. A frozen proposal tape cannot estimate the effect of rerouting later reads. This release reports the observed online 3b path and controlled replay separately.

### Why did the shallow pointer fail?

The [original grid](../astra47_gpu_pretrained_graph_epigate_256k/ASTRA47_GPU_REPORT.md) had 72 successful clean queries out of 288 across lengths. Of 216 first failures, 215 occurred at binding and one at authorisation. The query was parsed correctly in all 288. Only 2,642/4,608 clean facts were copied correctly. The 6,004 distinct background clauses produced no proposals per seed. Capacity could not explain these losses.

The implemented #102 pointer was already using word ends. It read the last subtoken of each alphabetic span at frozen block 8, projected to 64 coordinates, then classified a centred group of five words into six tags. A write needs two entity roles and exactly one relation. One bad tag can turn a complete sentence into no action. A single surviving source and relation can even become a read. See `engine47.py:68`, `ledger47.cu:13` and `failures47.py:14` in the sibling study.

| Seed | Complete exact triples | No output | Read in place of fact |
|---|---:|---:|---:|
| 24017 | 200 | 171 | 13 |
| 24043 | 233 | 135 | 16 |
| 24089 | 215 | 158 | 11 |
| All | **648** | **464** | **40** |

The [decoder census](stage1_harness/fixtures/binding102.json) comes from `binding_census.py:11`. All 504 missing triples are accounted for. No reversed or other complete wrong triple appeared on this clean slice. Gate success given exact binding was 641/648. Unconditional correct writes were 641/1,152. The first missing link was at hop 1, 2, 3 or 4 in 37, 9, 2 and 0 cases. Clean hits by required depth were 12, 8, 2 and 2 out of 18 each.

That identifies the loss at the decoder interface. It leaves open whether boundaries, contextual features, null calibration or the conjunction of hard tag decisions caused the missing proposals. A test of richer pooling should report how many formerly silent cases recover without increasing false mutations. The observed data alone do not isolate BPE as the cause.

## 2. Why the failure moved at 512K

[ASTRA-55](../astra55_gpu_np_cascade_epigate_512k/ASTRA55_GPU_REPORT.md) used a different backbone, training set, span representation and decision design. SPAN-PTR-v2 obtained **5,746/5,760 exact ordered triples** on OOD-55 across lengths, including 1,149/1,152 at 512K. Only 11/72 clean 512K answers survived. Two first failures were query errors, 31 were “roster” and 28 were “registry” factuality rejections. The clean gate saw many distractors too. Triple precision alone cannot predict chain survival.

For clause c and seed s the frozen first test admitted a proposal if

$$
M_s(c)=H_s(c)+\lambda_s P_s(c)-\tau_{F,s}\geq0,
\qquad H_s=(w_F-w_N)^\top\phi_s(c)+b_F-b_N.
$$

The held-clause sign test was **144/144 positive factual prompt margins on roster and registry combined**. “Accredited” was a separate comparison frame. The hybrid admitted 6/144. Of the other 138, 121 had negative probe evidence despite positive prompt evidence and 111 already had a negative fused score before thresholding. Merely removing the threshold could not rescue that group.

The reported shorthand −3 to −6.2 captures several seed medians. It misses the +0.870 registry exception. Pooled held medians were −4.64 for roster, −2.93 for registry and +8.35 for accredited. With matched triples relative to accredited, median changes in the probe were −13.738 and −11.042, against −0.511 and −0.798 in the weighted prompt. This is evidence of a frame-sensitive fitted direction. Word order and surrounding syntax also changed. No single cue has been isolated experimentally.

**A second why.** Does removing the fitted direction solve commitment? The [completed ASTRA-58 report](../astra58_gpu_prompt_cascade_512k/ASTRA58_GPU_REPORT.md) available during this task gives a negative result. The simple prompt sign alone also admitted 518/720 OOD-55 non-facts. The two-prompt control asks for factuality $P_F$ then, conditional on acceptance, current versus former status $P_T$. The selected one-pass alternative computes both from one distribution.

$$
P_F=\log[(p_A+p_R)/p_N],\qquad P_T=\log(p_A/p_R).
$$

At the locked thresholds −1.5 and 5.75 it called 0/2,649 proposed non-facts current but 887 retracted. It also called 1,872/2,664 current facts retracted. It answered 1, 6 and 0 clean 512K queries out of 72 on OOD-37, OOD-55 and OOD-58 respectively. Those are proposed actions, not necessarily successful deletes. The risk objective allowed one error to move into another action class. The new gate counts both kinds of destructive proposals, requires positive recall and separately checks live edits. No prompt model is embedded in this small training harness.

## 3. Stage A → Stage B under Law 5

Start with a stream over bytes, bounded names, three directed relation classes and a terminal query. The relevant state at time t is the set of distinctions that can change a future answer or permissible edit. The word “graph” supplies no operation. The following operations specify the distinctions retained and discarded.

### A. Propose possible operands

Let a word be a maximal ASCII alphabetic run of length at most 16. At consumed zero-based position i, use a 64-bit count, a 16-byte buffer and an overflow bit. Append letters until full, then suppress the whole overlong word through the next delimiter. On a delimiter emit either nothing or

$$
T_{\rm span}(x_{0:i})=(i,e,c,[i-|w|,i)).
$$

A capital initial puts the verbatim surface form in e, otherwise it goes in c. The other field is empty. A lower-case word is a possible relation **surface**, including ordinary function words. Its class has to be inferred. The span ID is the delimiter offset in a scanner instance. The stream interface provides absolute offsets. Clause-local instances use the clause origin as zero. Identical names copy identical bytes. There is no inferred identity across aliases.

**Prefix lemma.** Equal prefixes induce equal initial states and identical sequences of current-byte transitions by induction. Consequently the emitted tuples, silence and original bytes are bit-identical up to every cut for every suffix. There is no end-of-input flush or unconsumed delimiter. A word ending on the final observed letter is still pending. The proof applies to `causal_span_tokenizer.py:33` and `causal_span_tokenizer.py:57`. It is stronger than a finite list of suffix swaps.

The counter stops before overflow. With fixed-size words the scanner uses O(1) state and bounded work per input byte over the declared range. Unlimited absolute offsets would require logarithmic bits. Capturing all proposals would also grow with T. The reader keeps the original text, uses ordinary end-of-word copy addresses in every arm and installs pooled side information only at the consumed delimiter. Three modes expose raw bytes, untyped means, or means with a learned type vector. No extra sequence positions are introduced.

### B. Decide what the utterance commits to

At a punctuation boundary take the current completed clause within $x_{t-W+1:t}$, $W=160$ bytes. Longer clauses fail explicitly. Let $U_t$ be the proposals ending in that clause. Let $V_t$ be empty except on 3b. Then

$$
F_\theta(x_{t-W+1:t},U_t,R_{t-1},V_t)
\longrightarrow (a,s,r,o,q),\quad
a\in\{\mathrm{WRITE},\mathrm{RETRACT},\mathrm{REJECT},\mathrm{ABSTAIN}\}.
$$

The recurrent byte encoder resets at each clause. Its local attention variant applies a single causal scaled dot-product attention layer plus a residual feed-forward block. A second gated recurrent unit updates a width-64 state from successive terminal vectors. The current clause vector plus sequence state conditions both the six-tag pointer and four-way classifier. The head can compare two neighbouring words on each side **at clause closure**. It makes no commitment at the earlier word times. See `reader.py:79`, `reader.py:120` and `reader.py:147`.

The model copies two entity candidates in relative source/destination score order and requires one relation tag. The confidence q is the smallest selected top-two margin, multiplied by one million, truncated and saturated to unsigned 32 bits. It ranks proposals for eviction. It is not a calibrated probability of truth. Invalid operands preserve the independently predicted action bit for replay and cause no mutation. An explicit non-fact should produce REJECT and unresolved reference should produce ABSTAIN.

“Maya is Ali's mentor” and its negation can propose the same pair. The first should write (Ali, mentor, Maya). The second should leave existing state alone. A subsequent valid “Maya no longer serves as mentor for Ali” must remove the live relation. Polarity, temporal scope and argument binding are independently scored.

### C. Store, correct, read

$G$ is a partial function $(s,r)\mapsto(o,q)$ with recency order on at most 32 keys. WRITE replaces a matching value and refreshes recency. At capacity an incoming lower priority loses, otherwise the oldest minimum-priority key leaves. RETRACT deletes by key as in #102. REJECT and ABSTAIN are distinct labelled identities. $R$ carries unstructured sequence context. A factual update changes the table without any parameter update.

**Traversal lemma.** Starting from the queried source, zero first-broken index through j is equivalent to equality of every observed edge with the first j reference edges. Induct on j using single-valued lookup. The first divergent triple remains recorded even when another route later reaches the right answer. See `graph_ledger.py:48` and `graph_ledger.py:73`.

**Mutation lemma.** In a stream with at most 32 live keys, after every prefix the table equals the last accepted value of each key since its most recent successful retraction. Induct separately on insert, overwrite, delete and identity. Above capacity include eviction as a delete and priority refusal as identity. This certifies the update semantics given actions. It cannot certify the truth of an input assertion. The key-only rule is vulnerable to a stale cancellation of a former occupant after a correction. Score such a deletion as an error. An object- or version-guarded delete would be a separate experiment.

### D. Read before writing in 3b

Use the snapshot $V_t=\mathrm{read}(G_{t-1})$ ordered by surviving writes. Represent each slot by two virtual copy addresses. Each vector sums shared embeddings for the endpoint letters, its source/destination role, relation class and within-relation recency rank, divided by the square root of the number of terms. Keep the exact string behind each address. Rank refers to surviving writes, which can differ from historical mention order.

A single clause query attends to these keys and values through the existing projections. Add the resulting vector to the clause context. The same pointer can now select a local word or a virtual endpoint. Only after producing the transition does the ledger change. Empty memory contributes nothing. At evaluation the feedback loop is serial. Only the independent local encoding is batched. See `reader.py:32` and `reader.py:170`. Training uses earlier labelled training transitions for 3b. Its test snapshots contain only its own earlier actions.

At fixed width, memory is O(W + S) per active sequence with a fixed block factor. Causal local attention takes O(W) score work per token, O(W²) per W-byte clause. The single feedback read costs O(S) per closure. There is no dense attention matrix over all graph and text pairs. The 32-slot table lives on the host. Its bounded projections enter device memory. Output logs, the offline split, the common action tape and captured inputs are outside that bound. The implementation does not claim the historical packed 640-byte layout or prove physical VRAM flatness.

## 4. SOP-27 future-back inversion

Suppose a reader answers exactly after a million tokens at matched latency. Which distinctions must still be available? Two histories are equivalent for this task only if **every permitted future continuation** yields the same answers and edits. A safe compression may merge equivalent histories. Merging distinguishable ones creates a failure witness.

**Capacity theorem.** Fix m labelled keys with c independent possible destinations each. There are $c^m$ tables and any two differing tables are distinguished by a single appropriate read. Exact deterministic finite-precision storage therefore needs at least $\lceil m\log_2 c\rceil$ bits across all retained state. Add an absent value if absence is possible. If ordinal references are required, up to $m!$ distinguishable orders can arise even with the same table contents. A bound on text length alone does not bound these requirements.

The hidden assumption is that preserving linguistic evidence and preserving addressable commitments require the same representation for the same duration. Full causal attention retains keys and values for every token. Recurrence without a separate table asks a fixed vector to retain whatever distinctions future queries might demand. Neither token fragmentation nor recurrence by itself proves impossibility. The lower bound depends on independently queryable distinctions, including order and scope. A fixed 32-slot pilot can only justify million-token exactness under a bounded live working set, bounded names, controlled edits and sufficient contextual evidence. No constant bound handles arbitrary growing dictionaries.

### Per-obstruction T1 through T4 sieve

| Why the apparent barrier arises | T1 prototype or tooling artefact | T2 change basis or metric | T3 inversion or quotient | T4 bedrock certificate or limit |
|---|---|---|---|---|
| Too little space for long histories | The old extractor sometimes flooded slots. Here no clean 16K eviction occurred. | Count distinct live keys and competing scores instead of elapsed tokens. | Drop evictions or compress filler to an identity transition. A never-proposed fact remains absent. | Capacity theorem applies to live distinguishable states. A 16-fact clean failure is no evidence of a 32-slot capacity limit. |
| BPE broke binding | The archived tagger already used word ends and a hard cardinality test. | Measure absent, query-shaped, reversed and exact outputs separately. | Keep the gate fixed and replace operands. Then fix actions only. | The 24→67 versus 24→24 witness locates a bottleneck. A causal claim against BPE remains unproved. |
| A better factual prompt suffices | The hybrid mixed a fitted direction, a weighted prompt and a threshold. | Compare same triples across frames and count both false WRITE and false RETRACT. | Remove the probe and test the two semantic decisions on fresh clauses. | The 887 false retraction decisions refute sufficiency at the tested operating point. Prompting in general remains open. |
| W covers all scope | Last-clause success is possible with both names visible. | Fix the last W bytes and swap earlier clients or their order. | Read previous slots before acting, then erase or permute the relevant address. | A function of the identical suffix alone must return the same output. Two distinct required edits give a constructive impossibility witness. |
| A feedback graph resolves identity | An alias or old version can have disappeared. | Compare live rank with original mention rank and compare keys with versioned keys. | Reverse a correction followed by an old cancellation. Compare two histories with identical live snapshots. | If all retained state and the suffix coincide, deterministic feedback cannot recover the erased distinction. Current slots only solve the part of the task they preserve. |

**Suffix indistinguishability lemma.** In one history, the first two clients with mentors are A then B. In a second, they are B then A. Append identical filler longer than W and the same request about the second mentor. The required key differs. Suffix-only deterministic inference must fail at least once, with accuracy at most one half on a balanced pair. A recurrent state could retain the order. The theorem concerns equal observations, so it does not rule out such recurrence.

There is a stronger obstruction for these local copy heads. If the required subject is absent from every address in the current window, even a perfect hidden state cannot make the pointer copy it. The 3b virtual addresses alter the set of expressible outputs. Changing context and expanding this address set happen together. A gain would justify a subsequent comparison of context-only feedback against copy-only feedback.

Delayed cancellation needs the prior key and often a version. An aliased name may require a separate alias binding, and genuine ambiguity requires abstention. The generated bank tests delayed replacement, delayed deletion and ambiguous clients. It does not establish general alias resolution or recovery after eviction. The two mentors in its controlled prefixes have distinct clients and no intervening overwrite. A novel alias pair and a stale version are explicit next falsifiers.

### Recursive fold and self-peel

**Q1, universal attractor.** Once old text is unavailable, the relevant quantity is the set of future questions and edits that can still separate histories. Identical outputs today do not imply interchangeable future state.

**Q2, erasure boundary.** Remove the operands, the gate bit, the antecedent order or the stored key in turn. The first two have measured 2×2 effects. The latter two have constructive indistinguishability witnesses. A larger downstream transformer cannot invert an upstream erasure when no alternative observation survives.

**Q3, collision.** Two opposite pressures meet at admission. Higher recall helps an empty table but can destroy a live correction. An inverse operation must refer to the same version to cancel a write. Deleting by key after an overwrite is not the inverse of the old write. The 39-hit interaction and live-edit checks guard against treating these stages as independent.

**Conjecture to kill.** Typed spans with local attention improve end-to-end retrieval at the fixed budget. Reject that claim if only oracle cells improve or if live edits, ambiguity, latency or energy fail. A second conjecture is that 3b helps where 3a lacks a copy address. Demand more intact delayed answers than 3a at each fresh length and seed, in addition to all ordinary gates. The proposed mechanisms are still hypotheses.

## 5. What transfers across projects

| Local evidence | Operation retained or obstruction |
|---|---|
| [#97, ASTRA-36](../astra36_gpu_fused_nl5_32k/ASTRA36_GPU_REPORT.md) | Fuse byte routing, clause state and serial ledger actions only after a reference trace agrees. The fused NL5 reader's reported 2.58× batch-one speedup belongs to that implementation. This Python loop has no such measured advantage. |
| [#98, ASTRA-38](../astra38_gpu_precast_pareto_64k/ASTRA38_GPU_REPORT.md) | Pre-casting operands changes the serving cost. Numerical parity is precision-specific. At 64K the original fell to 193/1,152 and unlimited replay rescued 906 misses. That is a different obstruction from absent triples. |
| [#99, ASTRA-40](../astra40_gpu_priority_eviction_128k/ASTRA40_GPU_REPORT.md) | Retain the least-score then oldest replacement rule. Three distinct margins let prose tie real facts. Priority improved 32-slot 128K retrieval from 7.12% to 19.88%, far below the 128-slot result. |
| [#100, ASTRA-42](../astra42_gpu_span_confidence_256k/ASTRA42_GPU_REPORT.md) | Rank a proposed write by the weakest selected tag. The historical continuous score matched unlimited outcomes on 5,184 tests. Its gap and length penalties are absent from this fresh matched experiment. Confidence in a span does not establish commitment. |
| [#101, ASTRA-44](../astra44_gpu_epistemic_polarity_256k/ASTRA44_GPU_REPORT.md) | All 4,520 correctly extracted decoys were committed. A high-quality extractor can make a false update more damaging. Pair changes in speaker commitment at constant operands and score deletion attempts too. |
| [#102](../astra47_gpu_pretrained_graph_epigate_256k/ASTRA47_GPU_REPORT.md), [55](../astra55_gpu_np_cascade_epigate_512k/ASTRA55_GPU_REPORT.md) and [58](../astra58_gpu_prompt_cascade_512k/ASTRA58_GPU_REPORT.md) | Separate copy addresses, role selection, factuality and time. Probe-free $P_F\to P_T$ is an empirical control with a failed operating point. Here a four-action head has no pretrained semantic oracle. |
| [Weft Loom #61, local issue](../../weft_loom_pr61/issue61.json) | The live graph determines which copy addresses and attention inputs exist for a shared operator. This is a narrow instance of graph-conditioned computation. A graph read alone does not establish a benefit from arbitrary neural rewiring, proof search or composition of hyperedges. |

For the stronger #61 claim, freeze a trained 3b bank and the available endpoint features. Compare correct routing to a fixed incidence pattern, degree-matched shuffled connections and retrieval of the same strings without role links. Match calls and controller cost. A gain that vanishes with matched strings is explained by access. A claim about topology would need a new held-out composition split and uncertainty over independent fits. This pilot has three seeds and does not run that follow-up.

**External factual memory.** Write $W_{\rm mem}$ for the separately updateable map of fact keys to values. A finite clause buffer accumulates surface evidence. A salience score chooses which spans to consider and which old record loses at capacity. The four-action classifier separately determines authority to change $W_{\rm mem}$. The recurrent hidden state $R$ continues through background prose without an obligation to store every name. Editing a stored edge need not change any neural weights. A stale fact can still influence the recurrent state, so deleting the edge is not a certificate of forgetting it everywhere.

**Interposition audit.** The supplied search record scores architecture/silicon 3 and heritage, formal mathematics and verification 1 each. The useful transfers are state transport, bounded storage, exact finite enumeration and independent replay. FWHT/Monarch permutations, the S155 low-rank recurrence and a sparse cache do not implement keyed replacement plus ordered deletion without an additional address map. A corpus hit supplies possible stimuli, not a test-time name index.

The S142 knotted-cord and network hits offer a checksum analogy. A checksum cannot reconstruct a missing edge. Formal proof tracks motivate explicit witnesses and the verification tracks motivate mutation and isolated execution. Neither provides a proof of learned semantics. The S215 margin objective could regularise a later readout but would change this budget. Repository similarity for Weft Corpus, HoloSphere or SiliSense supplies no measured gain. No biological, quantisation or physical-manufacturing transfer was justified by these operations.

## 6. What the next run measures

The [protocol](stage1_harness/PROTOCOL.md) is the launch and scoring specification. All thresholds below are local design choices fixed before accelerator evaluation. They are not thresholds from the upstream issue.

| Arm | Input and context | Readout |
|---|---|---|
| 0 | Ordinary bytes, byte and clause recurrence, pointwise feed-forward head | Five-word pointer, four actions, ledger |
| 1 | 0 with typed pooling at emitted delimiters | Same |
| 2 | Bytes, bounded causal transformer and recurrence | Same |
| 3a | 2 with typed pooling | Same |
| 3b | 3a plus a read of previous live slots at each closure | Same pointer also sees virtual endpoints |
| A | Full causal attention over every unpadded byte, same typed input | Same extractor design and graph access as 3a |
| B | Ordinary recurrence without any graph reads or writes | Parallel seven-character answer decoder |
| Pool | Whole-word pooling without case type | Lightweight head as in 1 |

**Baseline identity.** Arm 0 retains the shallow pointer task and role constraints in a newly trained recurrent model. The actual #102 checkpoint used a pretrained attention backbone. Substituting it into Arm 0 would destroy parameter parity. It is preserved as the separate historical control. A is trained independently with the same extractor architecture, and compares prefill and a single terminal answer. It does not benchmark an open-ended continuation KV cache. B has auxiliary tagging supervision and an additional spelling loss. An empty B answer has no evidence of a live deletion and receives string credit only.

**Budget.** `arms_spec.py:35` counts a 256d embedding, two GRUs totalling $12d^2+12d$, mixer and norms $8d^2+4d$, pointer $6d^2+d+6(d+1)$ and gate $4(d+1)$. Total $26d^2+283d+10=124,618$ at d = 64. A width-4d pointwise block matches four attention projections plus a width-2d feed-forward block. 3b reuses projections. B adds $189(d+1)$ for 136,903. Tensor counts are checked in `reader.py:57`. Attention score products and serial feedback cost additional work. Matching parameters does not match FLOPs.

**Split.** `training_data.py:9` fixes 384 blocks per seed, each with 32 clauses. The three raw training byte counts are 658,064, 658,435 and 658,220. The ordered training hashes, evaluation hashes and separate label hashes in [splits.json](stage1_harness/fixtures/splits.json) agreed on both local interpreters. `training.py:39` implements optimisation. No model selection on either evaluation bank is allowed.

**Fresh grammar.** `benchmark_gen.py:120` generates 648 cases, over three seeds, three byte lengths, eight chains and nine tails. The last required link uses the second mentor. Each group includes the unchanged chain, affirmation, negation, hypothetical, quotation, live retraction, ambiguous client, delayed replacement and delayed retraction. The five explicit variants share operands. The live-retraction prefix installs that actual object in advance. Names and frames are disjoint from training. The canonical three relation nouns remain available in novel phrasings. Filler is synthetic. Role frequency and nonce-name morphology are potential shortcuts.

**Serving.** `run_gpu_stage1.py:60` measures the whole reader with synchronisation. `telemetry.py:7` integrates twice-picojoules as $\sum_i(t_{i+1}-t_i)(p_i+p_{i+1})$ for ns and mW. Divide by $2\cdot10^{12}$ for board joules. Aggregate joules before dividing by correct answers. Zero hits produce an undefined efficiency. NVML is board-wide. A separate optional whole-system counter supplies system energy. A missing counter leaves that comparison unverified. Peak VRAM is the framework's allocated peak. `run_gpu_stage1.py:194` requires zero allocated and reserved bytes after each arm and at exit. No CPU stub certifies a device teardown.

**Kill gates.** `diagnostic_replay.py:135` and `run_gpu_stage1.py:133` require more actual answers and more intact chains than 0 on every seed × group. Exact write recall, live corrections, live deletions and applicable ambiguity abstention must each reach 80%. Explicit rejection must reach 90%. Non-factual WRITE plus RETRACT and current-to-RETRACT are capped separately at 3%. The fresh groups contain 24 explicit non-facts each, so even one false commit fails there.

3b must additionally improve strict delayed hits over 3a. Allow at most 110% of Arm 0 serving time and 1 GiB peak allocation. Both board and system joules per correct answer must be measured and no worse than 0. A zero-hit reference cannot certify energy parity. These are conservative pilot decisions. Missing measurements, dynamics that only work under annotation, or any failed gate stop scale-up. There is no automatic longer run.

## 7. CPU verification and limits

The [SOP-27 coverage check](SOP27_CHECK.json) passed all eight mechanical checks over this report and the run card. That check measures coverage and file references. It is not an independent replication or a proof checker. The trust boundary is the pinned local source material, Python runtime and the separately invoked PyTorch child. The hand-rolled integer verifier uses explicit failures under optimisation. It checks deterministic finite behaviour, input pins and non-vacuous policy controls. It does not certify the absence of every possible malicious side channel, independence from pretraining, GPU numerical equivalence or clock authenticity.

- `verify_stage1_harness.py:41` checks every cut of three adversarial streams in all modes, a guarded iterator and extra real and synthetic cuts. `verify_stage1_harness.py:76` checks literal leakage, restricted imports, callable inputs, disjoint names, attention causality and read order.
- `verify_stage1_harness.py:120` exercises live edits, tie-breaking, low-priority refusal, every missing or wrong position through four links and a reconverging wrong path. `verify_stage1_harness.py:164` checks lengths, blind punctuation framing, minimal pairs, delayed references and all 648 annotated targets.
- `verify_stage1_harness.py:199` separates the two intervention axes with independent faults. It rejects refuse-all, accept-all and deletion gaming. `verify_stage1_harness.py:254` perturbs positive promotion controls to check fail-closed thresholds. Three added promotion mutants brought the total to 52.
- `neural_checks.py:9` tests equal-length changed suffixes at the actual width and checks the effect of a prior graph intervention. The smoke child runs two updates at width 16 for all eight configurations, then one fresh four-hop case and one entire frozen 16K case each. It checks finite logits, loss, gradient norm, parameter change, replay agreement and unavailable CPU hardware fields.
- `mutate_stage1_harness.py:73` changes actual source in temporary copies. A surviving false-retraction counter mutation prompted a direct proposal-count check. All **52/52** final mutants were rejected by their designated invariant with zero crashes. `run_r4.py:13` records normal isolated, optimised and warnings-as-errors modes.

| Check | Exit in all modes | stderr bytes | Identical stdout SHA-256 |
|---|---:|---:|---|
| Verifier | 0 | 0 | `b0920d19b288e6ec24952464aa8fbf6c2de8e1940d01dc805efce5b6050c36b2` |
| Mutation suite | 0 | 0 | `42e45aec67bf19e75ca326aa6c26ac47dcc4b6e96e2f45713b7c6f9cfb55f882` |

[Parity receipt](stage1_harness/R4_PARITY.json) and [release inventory](stage1_harness/SHA256SUMS). A clean copy containing just the inventory and its entries, with an empty home and explicit interpreter, passed strict checksum verification and repeated the six invocations. The resulting parity JSON matched byte for byte.

### CPU scanner measurements

One uninstrumented time pass and one allocation-traced pass per input, from [parser_cpu.json](stage1_harness/fixtures/parser_cpu.json). These are observations on this host. They exclude the downstream word-copy decoder, tensor construction and ledger. Full reader timing separately accounts for those operations.

| Input | Mode | Proposals | µs / byte | Peak traced bytes |
|---|---|---:|---:|---:|
| Frozen 73,843 bytes | Byte | 0 | 0.147 | 408 |
| Same | Pool | 11,923 | 0.334 | 570 |
| Same | Typed | 11,923 | 0.329 | 570 |
| Fresh 4,096 bytes | Byte | 0 | 0.144 | 408 |
| Same | Pool | 680 | 0.343 | 566 |
| Same | Typed | 680 | 0.340 | 566 |

**Decision for ASTRA-60-GPU.** Run only the sealed short-context experiment after exclusive release. Start with the [run card](stage1_harness/PROTOCOL.md). The historical diagnostics support testing recovery of missing operands under fixed authorisation. Whether any new arm improves usable retrieval at comparable cost remains unmeasured.
