VERDICT: PASS_WITH_FIXES | P0:0 | P1:6 | P2:14

**Method limits:** This session had read and search tools only, so I ran nothing. I derived every counterexample by tracing the source. I did not reproduce the R4 parity results, the kill counts or any SHA-256 digest. I checked the certificate arithmetic, the tree count and the threshold sweeps by hand.

## P0 (Blocking)

None. I found no way for the stock engine to return `verified` for a false statement. Only a certificate that passes the pinned Q_Schur reference check can verify, or an identity copy of such a node.

## P1 (Material)

**P1-1. An attacker's own withdrawn proof is ignored**
- **Location:** `n0sys/adjudicate.py:242-259`
- **Cause:** `incoming` holds only edges that hit the attacker record directly. Withdrawal propagates through the target's proof closure, but not through the attacker's.
- **Counterexample A (false refutation):** `R depends_on P`, `X retracts P`, `R refutes T`.
  - Querying `R` gives `refuted`, yet querying `T` also gives `refuted`, on the strength of `R`.
  - The witnesses for `T` omit `X→P`.
- **Counterexample B (masked refuter):** `R refutes T`, `C refutes R`, `C depends_on P`, `X retracts P`.
  - `C` is withdrawn but still defeats `R`, so `T` returns `abstain_unresolved_conflict` instead of `refuted`.
- **Coverage gap:** All three models (`MyGraphModel.conflict`, `my_conflict_status` and the engine) share this rule, so their agreement cannot expose it.
- **Fix:** For each source, define its attackers as the applicable conflict edges hitting any node in `closure(source)`. Update both models and add A and B as checks.

**P1-2. Re-recording a claim removes an uncontested refutation**
- **Location:** `n0sys/adjudicate.py:243-247`
- **Cause:** Refutations bind to a record ID, not to the proposition.
- **Counterexample:** `R refutes T1`, so the promotion of `T1` is `refuted`. Append `T2` with identical subject, statement, domain, assumptions and typed claim, then promote it with the same certificate. The result is `verified` with empty `conflict_witnesses`.
- **Impact:** Anyone who can append can hide a refutation, and the docs do not mention this.
- **Fix:** Apply `refutes` to every node with the same canonical (subject, statement, domain, assumptions, structured claim), or at least abstain and list the twin's attack as a witness. `retracts` can stay record-level.

**P1-3. The runner reports `verified` for a certificate unrelated to the node's claim**
- **Location:** `n0sys/runner.py:457-478`; `n0sys/verge_adapter.py:528-529`
- **Cause:** The binding check is skipped when the node has no `structured_claim`.
- **Counterexample:** Add a `claimed` node with statement `1=0`, domain `Q_Schur` and the canonical normalization assumption. Run `verify_certificate` on it with the valid 9/2 certificate. The receipt records `status: verified` for that node context.
- **Test locks it in:** `chk_runner_verge_adapter` (`verify_phase0.py:3161-3175`) expects this result for a node whose statement is `"st"`.
- **Fix:** When `node` is supplied without a matching typed claim, return a distinct status such as `abstain_unbound_claim`. Change the test to match.

**P1-4. An accepted write can permanently disable the graph**
- **Location:** `n0sys/graph.py:41-47`, `:297`, `:523` versus `:704-708`, `:761-766`
- **Cause:** Insertion uses `isinstance`, while the integrity check uses exact `type(...)`.
- **Counterexample:** `add_node(..., payload=OrderedDict(k="v"))` succeeds, and `deepcopy` keeps the subclass. Every later query then raises `integrity_violation` through `node_fields_invalid`. There is no delete operation to recover with. A `str` subclass in any string field does the same.
- **Fix:** Use exact type checks at insertion, or normalize payloads and strings to plain JSON types before storing them.

**P1-5. The independent model disagrees with the engine on a two-node graph, and the parity test cannot see it**
- **Location:** `n0sys/independent_checks.py:567-575`; `n0sys/verify_phase1.py:1861-1882`
- **Counterexample:** Claimed `S` supports claimed `T`; query `T`.
  - The engine returns `abstain_incomplete_closure`, which `chk_verified_requires_promotion` pins.
  - `my_adjudicate_status` returns `rejected_unsupported_promotion`.
- **Second divergence:** The model collapses an incompatible premise to `rejected_unsupported_promotion`, where the engine returns `rejected_incompatible_assumptions`.
- **Why it is hidden:** The 48 seeded parity graphs contain only `refutes` and `retracts` edges, never `supports` or `depends_on`.
- **Fix:** Add the standalone-claim rule and status propagation to the model. Generate proof edges and promotions in the parity test.

**P1-6. The mutation gate overstates coverage, and real guards can be removed undetected**
- **Location:** `INTERFACE_CONTRACT.md:222-224`; `n0sys/mutate_phase0.py:233-243`; `MUTATION_POINTS` in both verifiers
- **Composition:** 77 of the 88 Phase 0 mutants are labeled assertion sensitivity. Most flip the verifier's own expected constant, for example `"q_T_proven": "verified"` to `"refuted"`. Only 7 Phase 0 mutants change the implementation. The report labels this split honestly, but the coverage gate counts a constant flip as covering a check.
- **Guards whose removal should survive the whole suite, from reading every call site:**
  - `adjudicate.py:376`, which checks certificate assumptions against the original claim. Every test and fixture gives the claim and its promotion the same assumptions.
  - `verge_adapter.py:419-420`, `:426-427`, `:431-451` and `:453-461`, the interval bounds and witnesses. No test gives the runtime a bad `alpha_lo`, `alpha_hi` or `ray_lo`. Only `ldl_hi={}` is tested.
- **Fix:**
  - Add negative tests for those guards.
  - Add implementation mutants for the ray, LDL, pivot, interval, assumption-drop and runner-budget guards.
  - Compute coverage from semantic mutants only, and correct the contract wording.

## P2 (Minor)

1. **`n0sys/graph.py:481`, `n0sys/adjudicate.py:378`:** `subject` and extra payload fields are not bound to the certificate. A node with subject "Riemann hypothesis" and the canonical 9/2 statement verifies. Derive the subject from the typed claim or document it as unverified.
2. **`n0sys/adjudicate.py:245`, `:279-285`:** A refuter carrying an extra hypothesis is dropped silently, and the claim returns `verified` with no trace. This is documented behavior, but inapplicable attacks should appear in `reasons`.
3. **`n0sys/graph.py:61-83`, `:198-202`, `:586`:** `upstream_closure` and edge closure hashes omit promotion references, so they differ from the query closure for promoted nodes. `INTERFACE_CONTRACT.md:276-277` suggests they match. Clarify it.
4. **`n0sys/runner.py:134-135`:** A retrieval exception becomes an empty result with `rejected: 0`, which looks the same as no matches. Record an error marker.
5. **`n0sys/adjudicate.py:62-80`:** The result is frozen, but `conflict_witnesses` holds mutable dicts. Freeze or copy them on access.
6. **`n0sys/graph.py:335-337`, `:139`:** The node is committed before the final `deepcopy`, and `_snapshot` does not catch `RecursionError`. Payloads near the recursion limit can raise after being stored. Enforce a depth limit and build the return copy first.
7. **`n0sys/run_r4.py:292-312`:** The runtime lint misses `os.system`, `__import__`, `builtins.exec` and `from os import system`. Extend the rule.
8. **`n0sys/run_r4.py:244-246`, `:269-270`, `:612`:** A child timeout or a non-UTF-8 file causes a traceback instead of a reported problem. Catch `TimeoutExpired` and `UnicodeDecodeError`.
9. **`n0sys/run_r4.py:91-92`, `:271`:** The path scan covers only `/home/` and `/Users/`. Add `/root/` and Windows user paths, and use both markers in the lint pass.
10. **`n0sys/independent_checks.py:753`, `:788`, `:1253`:** Details return literals (`"1/4"`, `52`, `"1/2"`) that feed the report. Return the computed values.
11. **`n0sys/mutate_phase0.py:3-8`, `n0sys/mutate_phase1.py:3-8`, `n0sys/verify_phase0.py:3494`:** These say every mutation edits the verifier source, but many now patch implementation modules. Update the text.
12. **`PHASE1_REPORT.md:161-162`:** The "28 semantic / 112 assertion-sensitivity" baseline cannot be checked from this bundle. Cite evidence or remove it.
13. **`fixtures/F3_misleading_vocabulary.json:1`, `n0sys/verify_phase0.py:2533`, `:2880`:** "Certificate beta" and "per ruling" are undefined internal terms. Replace them.
14. **`n0sys/verify_phase1.py:1970-1976`, `:2050`:** The suite needs Python 3.10+ syntax and the interpreter's integer-digit limit, but no minimum version is stated. Document one.

## Verified Strengths

**Adjudication**
- Both conflict kinds count as attacks and counterattacks. One countered refuter does not mask a second direct one, and ungrounded cycles abstain.
- Any applicable attack on the target's closure blocks `verified`.
- Numerical observations and refutations cannot be promotion sources, and rejected or unverified premises cannot certify a claim.
- Proof cycles through promotion references are rejected at write time and detected again by the integrity check.

**Certificates**
- Family, reduced threshold, domain, displayed statement, original claim and promotion must all agree.
- The reference verifier always runs before the callback. The callback is called once with detached copies and is never retried, and a changed graph revision raises an error.
- By hand, `M(9/2)` gives D = (9/2, 16/9, 0), ray `[2,5,4]` is null, and `vᵀA1v = 4 > 0`.

**Fixtures and counts**
- The tree count is genuinely enumerated: T(0)=2, T(1)=2+2·2²=10, T(2)=2+2·10²=202. The literal 202 is only a cross-check.
- The F5 sweep rows and F7 interval rows match hand calculation, including strict `tau < 1/4` for `score > tau` and `tau <= 1/4` for `score >= tau`.
- `independent_checks.py` imports only the standard library.
- I found no bare `assert`. The arithmetic uses `Fraction`.

**Harness and docs**
- Crashes, `ERROR` results and malformed receipts earn no kill credit, and semantic mutants must also fail at a named witness.
- The gate requires identical stdout, exit 0 and empty stderr in all three modes.
- The manifest lists 33 files, which is every bundle file except itself. Unexpected files and symlinks fail the gate.
- The receipt parser rejects duplicate keys, non-object JSON and noncanonical text.
- The docs clearly separate the synthetic fixtures from the discovery benchmark, which they state has not been run.
