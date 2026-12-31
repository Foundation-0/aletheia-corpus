VERDICT: FAIL | P0:1 | P1:4 | P2:10

**Method and limits.** I read all 33 files in full. This session had only file read and search tools, so I executed nothing. Counterexamples are hand-traced through the source, and I checked the matrix, sweep and tree-count arithmetic by hand. I did not recompute any SHA-256 digest or re-run the R4 gate, so `R4_RECEIPT.json` and `SHA256SUMS.txt` are unconfirmed beyond file inventory and structure.

---

## P0: Blocking

### P0-1. Transfer adjudication returns `verified` over an uncontested refuter that applies in the target context
`n0sys/adjudicate.py:436-463` (independent model has the same gap: `n0sys/independent_checks.py:560-575`)

The source endpoint is evaluated only under its own assumptions (`evaluate(src_id, …)`). Its closure is never re-checked for conflicts under the destination's assumptions. The destination is the context the transfer is certified into, and it is reported as `query_node_id`.

**Counterexample.** All nodes use domain `Q_Schur`. N is the canonical normalization predicate and H is any hypothesis.
1. `S` is an exact 9/2 promotion with assumptions `{N}`.
2. `D` is an exact 9/2 promotion with assumptions `{N,H}`, built from its own original claim.
3. `R` has kind `refutation` and assumptions `{H}`. Add the edge `refutes R→S`.
4. Call `adjudicate_transfer(S, D, verifier)`.

**Trace.**
- For `S`, `applicable()` needs `{H} ⊆ {N}`, which is false. The refuter is dropped and `S` is `verified`.
- `D`'s closure does not contain `S`, so `D` is `verified`.
- No transfer proposal exists and `{N} ⊆ {N,H}`, so nothing is incompatible.
- The result is `verified` / `supported` with empty `conflict_witnesses`.

Under `D`'s assumptions `R` applies and is unopposed. If `D` used `S` through a `depends_on` edge, the same evidence would give `refuted`. This contradicts INTERFACE_CONTRACT §5, which says any active refuter in the closure gives `refuted` and that applicability is judged in the query context.

**Fix.** After building the union closure, run this and feed its witnesses into the result:
```python
active, witnesses = evaluation.conflict_state(nodes, dst)
```
- If `active`, return `refuted`.
- If there are witnesses but no active attack, never return `verified`.
- Keep the existing incompatibility check first.
- Mirror the change in `my_transfer_status`, and add this case as a test and an engine mutant.

---

## P1: Material

### P1-1. Duplicate worklist entries produce a false `refuted`
`n0sys/adjudicate.py:248-259, 271-275`

`pending = [edge.src_id for edge in targets]` is not deduplicated. An attacker with two edges into the closure is expanded twice, for example one that hits both the original claim and its promotion. Each expansion appends to `outgoing`, but `undecided` counts each incoming edge once. One defeated counter-attacker then decrements the count twice and wrongly activates the source.

**Counterexample** (same domain, no assumptions):
- `S retracts T`, `S refutes T`
- `A1 refutes S`, `B refutes A1`
- `A2 refutes S`, `S refutes A2`

**Trace.**
- `undecided[S] = 2` and `outgoing[A1] = [S, S]`.
- `B` is active, so `A1` is defeated. Processing `A1` takes `undecided[S]` from 2 to 0, so `S` is marked active and `T` is `refuted`.
- Correct result: `S` still has the undecided attacker `A2`, so the answer is `abstain_unresolved_conflict`. The set-based model at `independent_checks.py:495-504` gives that answer.

The error never yields `verified`, but it asserts a refutation the contract does not support.

**Fix.** Use `seen = {edge.src_id for edge in targets}; pending = list(seen)`. Add a randomized comparison against the `independent_checks` fixpoint.

### P1-2. Both reference models in `verify_phase0.py` contradict the contract
`n0sys/verify_phase0.py:1256-1268`, `1900-1911`, `1929-1935`

- **Attack chains.** Both models treat a source as contested if anything attacks it, even a defeated attacker. For `R→T, C→R, D→C`, the contract and runtime give `refuted` (tested at `verify_phase1.py:1891-1893`). These models give `abstain_unresolved_conflict`.
- **Applicability.** Both models ignore domain, node assumptions and `assumptions_required` on conflict edges.
- **Transfers.** `MyGraphModel` lets an incoming `transfers_to` edge reject a plain node query. Contract §5 says a transfer may affect only a transfer query.

Agreement between runtime and model holds only because the Phase 0 cases never go beyond two attack levels.

**Fix.** Replace both conflict blocks with the grounded fixpoint plus an applicability filter. Delete lines 1929-1935. Add cases with three attack levels and with conditional refuters.

### P1-3. "ALL KILLED" is mostly expected-value flips, and critical engine mutants would survive
`n0sys/verify_phase0.py:3584-4085`, `n0sys/verify_phase1.py:1972-2329`

| Mutant type | Count (of 140) |
|---|---|
| Assertion sensitivity: mostly flipped expected literals or inverted comparisons in the test file | 112 |
| Tagged `semantic` | 28 |
| Of those, edits to `graph`, `adjudicate`, `verge_adapter` or `runner` | 16 |
| Edits to `conflict_state`, `evaluate`, `closure` or `verify_certificate` in the adjudicator | 0 |

- `mut_engine_counteredge_kinds`, `mut_engine_uncontested_refuter` and `mut_engine_circular_ancestry` change only the expected string in the test, despite their names.
- The docstring at `verify_phase1.py:789-790` describes an engine mutation that does not exist.

Two soundness-critical mutants survive every suite by static trace:
1. **Delete `or not assumptions_subset(src.assumptions, dst.assumptions)` at `adjudicate.py:444`.** The only test with this shape is F1's `q_transfer_uncond`. It has a recorded proposal, so line 445 still rejects it. Without a proposal, a conditional result transfers into an unconditional context.
2. **Delete the attacker-assumption clause at `adjudicate.py:283`.** The only attackers with extra assumptions are also in a foreign domain, so nothing isolates this clause.

The report does say the two campaigns are reported separately. It does not give the split or the coverage hole.

**Fix.** Add engine mutants for `conflict_state`, each clause of `applicable`, each clause of the transfer guard, and certificate binding. Add the tests that kill them. Publish the 112/28 split in the report table.

### P1-4. Sealed fixture descriptions state results that are false
No check compares the descriptions with outcomes, and the digests pin the wrong text.

- **`fixtures/F6_pairwise_impossibility_G1_G2.json:1`** says G1 and G2 have "distinct dependency_closure_hash". The same file declares `"closure_hashes_equal":true`, and both the tests and the report require equality.
- **`fixtures/F1_conditional_vs_unconditional.json:1`** says the proposal is rejected "both as a node query and as a transfer query". Its own `q_T_uncond` expects `abstain_incomplete_closure`.
- **`fixtures/F4_verge_schur_9_2.json:1`** describes a "negative pivot hidden behind a zero L column". The actual factor is a genuine factorization of M(4) with `D = (4, 7/4, -1/7)` and no zero column in L.

**Fix.** Correct the three descriptions and the F4 notes. Re-pin the digests in `fixtures/benchmark.py:11-19` and `independent_checks.py:105-109`, then reseal.

---

## P2: Minor

1. **`n0sys/runner.py:83-84, 367`.** A statement containing a lone surrogate (`"\ud800"`) passes validation, then raises an uncaught `UnicodeEncodeError` when hashed. A deeply nested task can raise `RecursionError` from `_is_inert` (line 77). Convert both to `RunnerError`.
2. **`n0sys/runner.py:127-128, 218-219`.** A retrieval plugin that returns `None` silently falls back to built-in retrieval with `rejected = 0`. Fall back only when no plugin is configured.
3. **`n0sys/adjudicate.py:395-396`.** The adjudicator looks for `"rejected_incompatible_assumptions"`, but the callback protocol returns `"incompatible_assumptions"` (`verge_adapter.py:29`, `runner.py:154`). A custom callback's incompatibility is reported as `rejected_unsupported_promotion`. Accept the protocol string.
4. **`INTERFACE_CONTRACT.md:307-311`.** The error-code list omits `conflict_self_loop` (raised at `graph.py:529`). It also lists `dependency_closure_hash_mismatch`, which is an integrity-report label and never an exception code.
5. **`n0sys/run_r4.py:763`.** `files_scanned` is hardcoded to `len(DELIVERABLES) + 1`. In `--write` mode the new receipt and manifest are written after the scan, so they are not covered by it. Record the real count, and scan the generated text before writing.
6. **`PHASE1_REPORT.md:9-10, 45-57`.** State plainly that F5–F7 `verified` results depend on allowlisted synthetic witnesses, and that the refutation edges are supplied by the fixture. The stock engine returns `rejected_unsupported_promotion` for these promotions. Also say that this "Phase 1" is not the unrun discovery benchmark called Phase 1 in `docs/ISSUE1_EXCERPT.md:13`.
7. **`n0sys/independent_checks.py:806-821, 1265-1271`; `n0sys/verify_phase1.py:380-423, 683-689`.**
   - Several counted checks only read a recorded scalar back from a digest-pinned file. `chk_f5_threshold_no_perfect` performs no sweep. Real recomputation exists in other checks, so merge or relabel these.
   - Most of F6's `expected` block, including `closure_hashes_equal`, is never compared.
8. **`fixtures/F4_verge_schur_9_2.json:1`.** Four of the seven forged-certificate queries (denominator zero, epsilon, 19/4 and 4) claim 9/2 while the certificate states another value. They stop at claim binding (`adjudicate.py:378`) and never reach the arithmetic. The note that only the ray check catches 19/4 is therefore wrong for that query. Add variants whose claim matches the certificate.
9. **`INTERFACE_CONTRACT.md:228-229`.** The ban on model, vendor and CLI names has no scanner rule in `run_r4.py:333-362`. My search for common names found none. Add a rule or mark the item as manually reviewed.
10. **`README.md:24`.** "Every edge carries source, exact scope, time…" is inaccurate. Edges have no time field, only `seq`, and `scope` may be empty. Reword it.

---

## Verified Strengths (confirmed by reading code)

- **Conflict kinds.** `refutes` and `retracts` are handled uniformly. One countered refuter does not mask a second uncontested one in node queries.
- **Premise gating.** Rejected, numerical, refutation-kind and unverified premises cannot certify a promotion in the stock graph. Support proofs require identical subject, statement and typed claim.
- **Ancestry.** Cycles through promotion references are blocked at write time and detected again by the integrity check.
- **Certificate binding.** Family, reduced threshold, domain, original claim and assumptions are all bound. The pinned reference verifier must pass even when the caller's callback is lenient.
- **Callbacks.** Arity is resolved before a single call. Exceptions fail closed, arguments are detached copies, and graph changes during a query are detected.
- **Tamper detection.** Queries validate the whole graph first, including content IDs, insertion-time closure hashes, sequence contiguity and promotion annotations.
- **Q_Schur arithmetic.** I hand-checked the 9/2 factorization, the ray `[2,5,4]`, the interval witnesses at 4 and 5, and the 19/4 and negative-pivot forgeries.
- **202 trees.** The count comes from real enumeration and matches `T(d) = 2 + 2·T(d-1)²`, giving 2, 10 and 202. It is compared with 202 only afterwards.
- **Import independence.** `independent_checks.py` imports only the standard library.
- **Threshold bounds.** `tau < 1/4` for `score > tau` and `tau <= 1/4` for `score >= tau` are both correct, as are the maximum of 20/72 and zero perfect thresholds.
- **`-O` safety.** I found no bare `assert`, float literal or true division in the Python sources.
- **Mutation classifier.** Unexpected exceptions count as crashes, not kills, and a control probe checks this.
- **R4 design.**
  - It compares three modes byte for byte and regenerates the full receipt in `--check`.
  - It scans for `/home/` and `/Users/`, and rejects symlinks and unexpected files.
  - The manifest lists all 32 files other than itself.
- **README scope.** It clearly says the discovery experiment has not been run.
