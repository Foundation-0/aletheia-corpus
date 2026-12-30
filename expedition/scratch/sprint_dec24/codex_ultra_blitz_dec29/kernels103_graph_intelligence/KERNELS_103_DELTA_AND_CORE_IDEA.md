# KERNELS #103 — Delta & Core-Idea Analysis (re-fetch 2026-12-30)

Source: `Moissanite-Labs/kernels#103` (open issue, author `ahrazzle`, created 2026-12-30T19:37:23Z, updated 2026-12-30T21:32:17Z).
Raw bundle: `RAW_KERNELS_103_FULL_DEC30.json` (issue + comments + recent issues/PRs + timeline).
Previous local harvest: `raw_issue_103.json` / `raw_comments_103.json` (14:43, issue had 0 comments, updated_at 19:37:23Z).

## Executive Summary (<= 35 lines)

- Comment count: **1 total** (was **0** at previous harvest). The single comment is **NEW**.
- Newest comment: id **8235303550**, author **ahrazzle**, **2026-12-30T21:32:17Z** (issue updated_at matches).
- Timeline events (3): cross-reference to `Foundation-0/eoy26#3` (21:13:47Z), cross-reference to PR **#104** "Add prompt-cascade epistemic-gate 512K falsification study" (21:16:32Z), and the new comment (21:32:17Z).
- **NEW content since earlier snapshot:** one follow-up comment after #104 (verbatim below). No edits to the issue body (body identical to previous harvest).
- **VIBE-FLASH-KERNELS103-GPU-SHIP status: NOT posted.** No comment from any automation account on #103 (only comment is ahrazzle's); no PR with branch `feat/kernels103-stage1-graph-reader-benchmark` exists (all PRs #84–#104 are ahrazzle's). The ship brief was prepared locally but never executed against GitHub.
- **Exact #103 long-context mechanism(s):**
  1. Graph-aware tokenization: parallel typed-span stream (entity boundaries, entity IDs, relation candidates, source offsets) bridging text and graph.
  2. Local clause/window transformer specializing in binding entities/relations and deciding write/retract/reject/abstain — replacing the shallow pointer; recurrent mixer keeps sequential state; graph stores persistent facts; no full-conversation KV cache.
  3. Negation/retraction discipline: "Maya is not Ali's mentor" must produce candidate operands but must NOT commit the edge; tokenization proposes structure, contextual inference decides assertion status.
- **NEW comment's core finding (the sharpest long-context signal):** after #104, the changed pointer (SPAN-PTR-v2) extracts **all 5,760/5,760 clean operands** on fresh OOD-58, yet **both gates score 0/72 clean retrieval at 512K**; the locked cascade's zero-false-addition result **masks 1,872/2,664 true current facts classified as retract**; "a retract label deletes only if a matching key exists". Conclusion: extraction and memory capacity are solved; **clause-local scope/polarity is the remaining semantic bottleneck** — exactly the local-transformer experiment #103 proposes.
- **Top 3 gaps vs ASTRA-61 Stage-1:**
  1. **Scope/polarity model never implemented.** ASTRA-61 Arm 1 scored **0/72 on negations** (negated/conjectural tails emitted WRITE and overwrote live values); the fix (proposal-conditioned gate with matched affirmative/negated/hypothetical/quoted pairs) was only *proposed* in the report, never run. #103's new comment makes this the central experiment.
  2. **Retraction semantics gap.** #103 comment: true current facts are misclassified as retract (1,872/2,664) and retract must require a matching key. ASTRA-61 observed 2,952 RETRACT proposals on current facts (Arm 1) but had no pre-registered max-false-deletion / current-fact-recall thresholds.
  3. **Pre-registered short-gate protocol missing.** #103/#104 mandate 4–16K fresh held-out syntax, pre-registered minimum current-fact recall / maximum false additions / maximum false deletions, and no scaling to 512K until the short gate passes. ASTRA-61 ran 4–16 KiB but reported PARTIAL_DIAGNOSTIC_WIN with post-hoc next steps instead of a pass/fail gate.

## Verbatim Comment Transcript

Total comments on #103: **1** (<= 10, so all comments shown). The single comment is marked **NEW** (posted after the previous harvest; previous harvest had zero comments).

### NEW — comment id 8235303550, author ahrazzle, 2026-12-30T21:32:17Z

> Follow-up after #104: the changed pointer now extracts all 5,760 clean operands on the fresh OOD-58 bank, yet both gates achieve 0/72 clean retrieval at 512K. The locked cascade's zero false-addition result masks 1,872/2,664 true current facts classified as retract across the held clause banks. A retract label deletes only if a matching key exists. This makes the local-transformer experiment more targeted: fix SPAN-PTR-v2, token stream and ledger, compare the existing probe against a small trained clause-local scope/polarity model, with annotated actions as a diagnostic ceiling. First use 4–16K fresh held-out syntax and matched pairs, each with and without a live matching edge. Distinguish hypothetical/quoted/negated statements from explicit corrections and revocations; support abstain/no-op. Pre-register minimum current-fact recall, maximum false additions, maximum actual false deletions, and true update/retraction recall; log action labels separately from ledger effects and final retrieval. Report infeasibility if no threshold meets all constraints. No retuning on OOD-58 or scaling to 512K until the short gate passes. This isolates whether local attention can resolve the remaining semantic bottleneck, without confounding it with extraction or memory capacity.

### PRIOR

(None. Previous harvest captured zero comments.)

## Side-by-Side: #103 Mechanism vs ASTRA-61 Stage-1

| #103 Mechanism | Long-Context Problem Solved | Tested in ASTRA-61? | Exact Gap / Next RTX 3080 Experiment |
|---|---|---|---|
| Graph-aware tokenization: parallel typed-span stream (entity boundaries, IDs, relation candidates, offsets); compare vs byte/subword, whole-word pooling, learned entity tokens, dual text/graph representation | Binding facts from fragmented tokens at long context; #102 showed 215/216 first misses were pointer binding failures | **Yes, partially.** Arm 1 typed spans: 69 answers / 63 intact paths vs Arm 0 byte pointer 11/10; recovered all 648 fresh queries and 6,197/10,512 triples. Whole-word pooling arm failed (22/648 queries matched). | Binding gain did not transfer to historical bank (Arm 1 scored 0/360 there). Next: span-aware tokens + proposal-conditioned gate, matched train/test splits and parameter budget. |
| Local clause/window transformer for binding + scope/polarity decisions (write/retract/reject/abstain), replacing shallow pointer; no full KV cache | Negated/hypothetical/quoted statements overwriting live facts at 256K–512K; both #104 gates at 0/72 clean retrieval at 512K despite perfect extraction | **Yes, but wrong shape.** Arm 2 (local attention on bytes) and Arm 3a (spans + causal clause attention, <=160-byte clauses) were linear gates, not a trained transformer over the span stream; 3a *hurt* (31 vs 63 intact paths); Arm 1 still 0/72 on negations. | **Biggest gap.** Implement a small trained clause-local scope/polarity model over the fixed SPAN-PTR-v2 token stream + ledger, with matched affirmative/negated/hypothetical/quoted pairs, abstain/no-op support, annotated-action diagnostic ceiling. |
| Negation/retraction discipline: candidate edges proposed but not committed; retract deletes only if a matching key exists | False updates and false deletions of true current facts (1,872/2,664 misclassified as retract in #104 cascade) | **Partially.** RETRACT/WRITE/REJECT/ABSTAIN actions implemented; Arm 1 proposed RETRACT on 2,952 current facts and scored 0/72 negations; errors observed in detail. | No pre-registered thresholds. Next run must pre-register minimum current-fact recall, maximum false additions, maximum actual false deletions, true update/retraction recall; log action labels separately from ledger effects. |
| Constant-size memory: recurrent state + 32-slot graph ledger, bounded window as control | Serving at 64K–256K+ with constant memory (advantages of #97–100) | **Yes.** 32-slot single-valued ledger, two recurrent levels, 124,618 params per graph reader; 0/144 delayed hits though. | Memory capacity is NOT the bottleneck (#104: 0/72 at 512K despite 5,760/5,760 extraction). Do not scale context until short-gate polarity passes. |
| Multi-hop retrieval scoring (1–4 required links, hop-count retrieval) | Multi-hop chain retrieval along clean paths | **Yes.** Paths of 1–4 hops; Arm 1 retained 27 multi-hop paths, but all fresh strict hits from Arms 2/3a were single-hop. | Multi-hop only survived with spans alone and no attention; re-check hop-count breakdown in the next gated run. |
| Experiment protocol: 2x2 diagnostic replay (actual vs annotated operands x locked vs annotated write decisions), then short-context 4–16K gate before any 64–256K scaling | Prevents confounding extraction vs inference vs memory capacity | **Partially.** ASTRA-61 ran matched arms and locked-decision substitutions (Arm 0 decisions + Arm 1 operands gave 96/84), but no annotated-ceiling arms and no pre-registered pass/fail gate. | Add annotated-action ceiling arms and a pre-registered short gate; report infeasibility if no threshold meets all constraints; no retuning on OOD-58. |

## Notes

- Issue body is unchanged since the previous harvest (same updated_at 19:37:23Z before the comment; body text identical).
- Sibling activity: PR #104 (prompt-cascade epistemic-gate 512K falsification) cross-referenced on #103 at 21:16:32Z; PRs #95–#102 are the preceding ComplexSpinor study chain, all by ahrazzle.
- All GitHub access was read-only (`gh api` GETs). Nothing was posted, pushed, or edited.

## SHA-256

(Computed after writing; see bottom of file.)

- `RAW_KERNELS_103_FULL_DEC30.json`: `bf18106b5f056ca2ed6cafdcd3b842349d6d9dd23725f6696e8e17973edec641`
- `KERNELS_103_DELTA_AND_CORE_IDEA.md` (this file, before hash append): `3aacf1b9b6a1bc00527e6267ff2e2cde258dcb5807013325e935d7e9da07dd49`
