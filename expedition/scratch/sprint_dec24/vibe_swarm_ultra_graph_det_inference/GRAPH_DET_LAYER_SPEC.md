# GRAPH_DET_LAYER_SPEC.md — Deterministic Graph-State Inference Layer: Excavated Bottlenecks & Design Constraints

**Author:** `flash-graph-excavate` (Architecture & Issue Excavator)
**Board:** `ultra-graph-deterministic-inference-layer`
**Sources excavated (read-only, live):**
- `moissanite-labs/kernels#103` — Graph-aware tokenization & local transformer for global graph memory (+ all comments: #102 replay, 8-reader study, clause-local transformer, PRs #105–#109, provenance-graph lazy adjudication, DAWG-8)
- `moissanite-labs/kernels#113` — Collective communication schedules for sparse Cayley interconnects
- `Moissanite-Labs/weft-loom#96` — Graph-structured inference: tokenization, attention, executable weight topology (+ PR #97 bounded CPU pilot)
- `siliconcordat/loom#15` — Low-radix Cayley interconnects as AI compute fabric (+ PR #16 matched-budget eval)
- Open PR conventions: `#100` (SPANCONF-32), `#101` (EPIGATE-SPAN-32), `#102` (pretrained graph epistemic-gate), `#112` (symmetry-cancellation provenance graph, OPEN), `#77` (observer medium deconvolution), `#111` (DAWG-8 speculative decode)

---

## 1. Exact open bottlenecks (evidence-backed, ranked by measured impact)

### B1. Binding / extraction is the dominant failure — NOT memory capacity, NOT write authorization
- kernels#103 body: in the #102 frozen replay, **215 of 216 first misses** along required clean retrieval chains came from the learned pointer **failing to bind the fact**; only 1 came from write authorization.
- 2×2 diagnostic (actual vs annotated operands × locked vs annotated decisions): correcting **operands alone** raised clean-path hits 24 → 67 of 72; correcting **actions alone** left 24 unchanged. → Fix binding first.
- Pretrained gate recovers **533/576** stressed 256 KiB answers with the historical extractor fixed, but the independently learned reader gets only **15/72** at 256K BPE tokens. The gap is extraction/binding, not gating.
- All 8 from-scratch graph readers (32 slots, 124,618 params) **failed all three 80% thresholds** (exact write recall, live corrections, live deletions) in 12/12 groups; arm 3b emitted **no valid triple** even when all required names were available (24 cases).

### B2. Polarity / negation / discourse scope — the semantic wall attention-only cannot cross
- One-word change: "Bodicez's partner is Dudokit" vs "…is **not** Dudokit" produced the **same triple**; the small transformer **wrote all 72/72 possessive-form negations** (with and without a live key); the linear probe rejected all 72.
- Clause-local transformer: **61/216** vs linear probe **157/216** vs annotated actions **216/216** (same predicted operands). SPAN-PTR-v2: all 540 links + 216 queries across 3 seeds.
- Root cause diagnosed: the small transformer taps only layer 17 through a randomly-initialized, unwhitened 1536→24→64 bottleneck that **wipes pretrained negation directions**; the probe reads the full 1,536-dim whitened representation across frozen layers 10/17/22.
- Discourse scope (kernels#103 provenance-graph study): adding ONE preceding sentence marking an entry binding/nonbinding cost 3 answers (32→29 of 72) and produced **43.06% isolated false-acceptance** on nonbinding entries → verdict DO_NOT_PROMOTE. Scope/binding-status is a first-class state variable, not an afterthought.
- EPIGATE-SPAN-32 (PR #101, negative result): key-poisoned accuracy collapses **95.31% → 25.95%** (16K) and **93.92% → 27.95%** (256K); the gate **commits 4,520/4,520 exactly-extracted decoys**; 256K multi-hop falls **310/336 → 94/336**; learned retractions **0/288** per cue; oracle-threshold OOD false-write lower bounds **63.02–80.54%**.

### B3. Multi-hop composition breaks under any upstream edge error
- PR #112 (symmetry-cancellation provenance graph, OPEN): pairwise operator K4 = 72/72 isolated but **50/72 end-to-end** — all 22 misses trace to upstream edges misclassified by the cyclic operator, which **break the multi-hop chain before the competing key**. Cyclic operator C3 failed short tasks (**193/648**, gate >500) and edit-stress (**1/216**, gate >162) via signal dilution (345/418 disagreements = 3-row averaging classifying a true write as nonbinding).
- Proposed fix on record: margin-confidence gate (trust single-row classification when margin > ~1.0; apply cyclic cancellation below). Single-row OOD margin on losing edges averaged 1.393 vs 0.633 cyclic (6.18× ratio).

### B4. Long-context memory collapse at 64K–1M+ tokens (and the exact boundaries measured)
- FIFO-32 at 256K: evicts **6,216** exact entries across 19,318 replacements and falls to **34/576**; SPANCONF-32 evicts **zero** exact entries and matches unlimited NL5 replay (541/576 = 93.92% at 256K). TAU-SPANCONF-32 cuts prose writes **53,152 → 98 (542×)** at the cost of one lost 64K answer.
- Full-KV prefill boundary measured exactly: **112,236 pass / 112,237 fail** (PR #102).
- Flat-memory achievements to match: GATE memory **flat 824.73 MiB** from 16K→256K at 12,293 tok/s; provenance-graph peak **exactly 3,178,189,824 bytes (3,030.9 MiB) at every length 16K–512K, zero growth** (PR #112); 3,189.11 MiB flat at every length (lazy-adjudication study); 1 GiB cap passed 12/12 groups.
- Honest negatives on record: geometry-free S1 admits 5,511 validation prose writes (vs 8 for geometry-aware S5); **neither SPANCONF-32 nor the trained gate rejects negation** (173/198 and 171/198 negated decoys returned); 5 normalized WikiText sentences overlap train/test pools.

### B5. Observer / medium-noise inversion — local improvement ≠ global improvement
- PR #77 (real-silicon observer medium deconvolution): **0/3 preregistered hypotheses confirmed.** (a) Single-layer output repair: local layer MSE **−38.6%** yet raw perplexity **rose** 20.5425 → 20.6078 — Euclidean-vs-logit-Fisher geometry mismatch exposed. (b) Uncorrelated white-noise boundary confirmed: cross-position pilot calibration **cannot beat raw** when injected noise is already uncorrelated (transfer error ratio 1.00357 vs gate ≤0.95). (c) Looped-pointer baseline never cleared chance (2.66–3.53%) — premise gate failed before stopping rules could separate.
- PR #112 symmetry-cancellation: pairwise operator achieves **zero order flips under presentation reversal** (72/72 isolated) — the clean deterministic signal exists; the cyclic (medium-averaged) operator dilutes it.

### B6. Interconnect/fabric constraints (kernels#113, loom#15) — graph certificates do NOT auto-convert to end-to-end wins
- 432-node degree-3 directed Cayley graph (diameter 6, mean distance 2134/431 ≈ 4.9513, no reciprocal arcs, vertex-symmetric, survives any single-node deletion at worst-case diameter 7).
- Exact MoE AllToAll peak arc bytes vs generalized Kautz comparator: **uniform −38.4%, Zipf −16.0%, hot −15.4%** — exact graph-certificate reductions, **not** measured speedups.
- Matched-budget hardware eval (loom PR #16): **NO_PROMOTION on both arms.** Chiplet arm won 1/5 workloads (moe_uniform −10.08% energy) but p99 tail regressed up to **+3481%**; rack arm 0/5, p99 up to **+1152%**, cable energy 0.4 pJ/bit/m dominated ID-local TP/CP traffic. Routing certificates passed (channel dependency acyclic 22/22; 1-arc-fault reroute re-certified 10/10) yet the exact peak-congestion win (1551/2 vs 2303/2, −32.65%) **did not convert** once wire length, placement locality and p99 tail were enforced.
- loom#15 matched control: Cayley has 32.65% lower **peak** arc load than Kautz under equal-split shortest-path routing — **not** lower mean hops (4.951276 vs 4.941781) or measured throughput.

---

## 2. Design constraints the Deterministic Graph-State Layer MUST satisfy

### C1. Zero-shock coupling into a pretrained transformer residual stream: |ΔL₀| = 0
- Must be anchored on the **full-width probe representation** (whitened, multi-layer: layers 10/17/22 pattern from #103), NOT a randomly-initialized bottleneck — the 1536→24→64 bottleneck is proven to destroy negation directions.
- Zero-shock must be verified at the **output/logit level**, not local layer MSE (PR #77 lesson: local MSE −38.6% with global perplexity increase). Require bit-exact parity conventions: 0 token diffs (DAWG-8: 0/70,590 across 240 generations; PR #102: counterfactual and parity discrete diffs = 0).
- Gated coupling: the layer may only write into the residual stream through a gate whose closed state provably yields |ΔL₀| = 0 (identity), with the gate open state measured separately.

### C2. Bounded memory per token (bytes/tok), flat across context length
- Reference points to match or beat: 32-slot ledger = **640 B/seq**; flat 824.73 MiB (16K→256K); exact flat 3,178,189,824 bytes (16K→512K, zero growth); 1 GiB cap.
- Spec must state explicit **bytes/event** and **bytes/tok** for the graph state, with peak allocation reported at every context length and zero growth proven (not assumed).

### C3. Exact provenance / replayability
- Append-only event log with **lazy query-time adjudication** (P2 pattern: 500/648 short, 62/72 at 512K, clears retrieval + flat-memory gates) over stepwise adjudication (P1: 70/72 at 512K but fails scope).
- Every proposed fact kept with provenance; adjudication deferred to query time; retraction deletes only if a matching key exists (guarded retraction: key + object guarded).
- Ship conventions: `SHA256SUMS.txt` + `sha256sum -c`; `RAW_OMISSIONS_PROVENANCE.json` pinning raw-table row counts/bytes/SHA-256; pure-stdlib independent CPU verifier recomputing every published table from shipped CSVs; **byte-identical output across `python3 -I -B`, `-I -O -B`, `-I -B -W error`**; **0 `__pycache__` / PYCACHE=0**; **WEIGHTS=0**; mutation campaign with published kill rate (precedents: 35/35, 55/55, 61/61, 65/65, 178-family, 613-case); zero bare `assert`s; stdlib `int`/`Fraction` only, zero floats for exact-claim code.

### C4. Observer / medium-noise inversion (separating deterministic signal from probabilistic medium interference)
- The deterministic graph state must be invariant under presentation-order reversal (pairwise symmetry-cancellation pattern: zero order flips) while the probabilistic medium (attention over text) is not.
- Must respect the **uncorrelated white-noise boundary**: no calibration scheme can extract signal from a medium whose noise is already uncorrelated (PR #77) — the layer must not claim noise-cancellation it cannot deliver; it must instead provide a **clean deterministic channel** whose output does not pass through the noisy medium at all.
- Geometry discipline: any coupling metric must be measured in **logit/output space** (logit-Fisher geometry), never bare Euclidean layer space.

### C5. Causal, budget-charged structure proposal (from weft-loom#96-A)
- Tokenizer/graph layer may **propose** candidate structure (typed spans, entity IDs, relation candidates, source offsets) but must NOT determine truth, scope, or entailment alone; assertion status, coreference, temporal validity, ambiguity require contextual inference.
- Any candidate parser/tagger must be **causal** and **counted in the resource budget**; no gold offsets, no lookup of test entity names, no supplied relations in the deployed arm.
- Keep provenance and ambiguity; permit resegmentation and multiple hypotheses; preserve ordinary text for cases not captured by the graph.

---

## 3. Exact kill gates & matched null baselines (pre-registration template)

### G1. Retrieval gate
- Exact answers AND intact chains must both beat the matched baseline; report by hop count; first-broken-link attribution (abstention vs overwrite vs deletion) required (precedent: 99 abstention / 47 overwrite / 9 deletion of 155 misses).

### G2. False-update gate
- ≥90% explicit rejection of false updates; ≤3% predicted writes or retractions on negative pairs; matched assertion/denial pairs with held-out names and syntax.

### G3. Current-fact gate
- ≤3% retractions of true current facts; minimum current-fact recall pre-registered; true update/retraction recall reported separately from ledger effects and final retrieval.

### G4. Ambiguity / abstention gate
- ≥80% abstention on ambiguous/hypothetical/quoted/negated items; system must not pass by refusing all writes (explicit anti-null clause).

### G5. Resource gates
- Time ≤110% of baseline arm; peak allocation ≤1 GiB (or pre-registered flat budget); energy per correct answer reported (board-only NVML power, whole-system reported separately as unavailable when true); bytes/tok flat across 16K/32K/64K/128K/256K/512K.

### G6. Zero-shock gate
- |ΔL₀| = 0 exactly (bit-exact, 0 token diffs) with gate closed; gate-open deltas reported separately in logit space.

### G7. Scale stop-gate
- 16K short gate must pass before any OOD-58 or 512K run; **no retuning on OOD-58**; report infeasibility (SHORT_GATE_INFEASIBLE) if no threshold meets all constraints; disjoint fresh-syntax holdout batteries (dual/T1–T4 holdout pattern).

### Matched null baselines (all must be shipped and scored)
1. **Softmax / full-attention baseline** at matched extractor and graph access (precedent: full attention + graph arm A = 56/51 fresh, 301.89 MiB peak — memory-heavy).
2. **Linear attention / recurrence-only baseline** (precedent: arm B recurrence-only 96 fresh / 51 live, 0.51× time, 3.47 J/hit — but matched only empty strings, no graph credit).
3. **Scrambled-edge / topology-breaking null** (precedent: scrambled null scored **1/648** in PR #112) — verifies the graph layer does not cheat via lexical leakage.
4. **Fixed-interconnect / fixed-tape null** (weft-loom#65/#97 precedent: learned wiring 512/512 **tied** fixed-bus MoE 512/512 → no promotion; left fold 241/512; random reductions 164/512). A win only against a weak left-fold baseline or oracle wiring does NOT establish the hypothesis.
5. **FIFO eviction null** (FIFO-32: 34/576 at 256K vs SPANCONF-32 541/576).
6. **Byte-pointer / whole-word pooling nulls** (arm 0: 11/10 fresh, 0/0 live; pooling: 0/0).
7. **Annotation ceiling** (annotated actions 216/216, 432/432 committed) — diagnostic ceiling only, never counts as learned inference.

### Verdict vocabulary (use exactly)
`SHORT_GATE_INFEASIBLE` · `DO_NOT_PROMOTE` · `NO_PROMOTION` · `partial fail` · `PASS` — with pre-registered thresholds, paired seeds (≥5 for learned comparisons), effect sizes and uncertainty, and negative results published.

---

## 4. What the deterministic graph-state layer must NOT claim (honest scope)

- Cannot resolve ambiguous semantic extraction **before** entity/relation canonicalization (binding is the proven dominant bottleneck; a deterministic layer over badly-bound operands inherits the failure — 215/216 first misses).
- Cannot determine truth/scope/entailment from structure proposal alone (weft-loom#96-A); discourse scope (binding/nonbinding) remains a contextual inference problem (43.06% false-acceptance precedent).
- Cannot beat the uncorrelated white-noise boundary (PR #77); cannot claim end-to-end/energy wins from graph certificates alone once wire length, placement locality and p99 tail are enforced (loom#15/kernels#113: −32.65% peak congestion did not convert; +3481% p99 regression).
- Unbounded-width NP-hard subgraph queries remain out of scope; bounded fan-in/dependency-depth caps must be explicit (weft-loom#96-E: separator/cut rank, fan-in, dependency depth, routing entropy are the analysis tools).
- Singleton-admission threshold impossibility on record (weft-loom#97: 1/4 < 1/2 < 3/4) and universal 1/4 local-probe bound with minimal greedy-rank counterexamples — any admission threshold claim must confront these.

---

## 5. Handoff to `@astra-graph-ultra` (architect) and `@flash-graph-verify` (verifier)

- **Architect:** synthesize the Deterministic Graph-State Layer against B1–B6 under constraints C1–C5, with separation theorems paired to the measured walls above (negation wipe-out, multi-hop chain breakage, FIFO cliff at 256K, full-KV prefill boundary 112,236/112,237, EPIGATE poisoned collapse 95.31%→25.95%), exact constructive complexity (O(1)/O(log N) update/query, explicit bytes/event), zero-shock gated coupling |ΔL₀|=0 anchored on full-width whitened multi-layer representations, and an explicit cannot-solve list with minimal counterexamples (Section 4).
- **Verifier:** independently verify every theorem/bound/identity with 0-shared-code stdlib `int`/`Fraction` Python (zero floats, zero bare asserts, byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`, 0 B stderr, PYCACHE=0); run adversarial stress (multi-hop, aliasing/reassignment, contradiction cycles, N=4096..65536 event chains) and ALL matched nulls in Section 3 — especially the scrambled-edge null (must stay ~1/648, not leak lexically) and the fixed-interconnect null (must not tie at ceiling like weft-loom#97).
- **Both:** follow the ship conventions in C3 (SHA256SUMS, RAW_OMISSIONS_PROVENANCE.json, independent CPU verifier, mutation campaign, WEIGHTS=0) and the verdict vocabulary in Section 3. Fast-ship target: `moissanite-labs/kernels` PR upon `[FINAL_SEAL]`.

---
*Excavated read-only from live issues/PRs on 2026-12-31. All numbers above are quoted from the cited issues/PRs; no new experiments were run by this role.*
