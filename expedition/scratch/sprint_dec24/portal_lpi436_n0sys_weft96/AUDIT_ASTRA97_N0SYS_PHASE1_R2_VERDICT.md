VERDICT: FAIL | P0:8 | P1:18 | P2:5

## Audit scope and execution

Inspected all 29 files in the snapshot, including every Python module, mutation definition, fixture, Markdown document, manifest and receipt. All testing was read-only. Adversarial fixture and source variations were evaluated in memory. No files were created or modified.

The supplied R4 check passes. I independently reproduced its execution results and verified the raw subprocess output across all three modes. However, **the passing gate does not establish the claimed soundness**.

| Component | Reproduced result | Audit assessment |
|---|---:|---|
| Phase 0 verification | 65/65 | Passes with coverage gaps |
| Phase 0 mutation | 79/79 killed | Weak mutations and unsafe classification |
| Phase 1 verification | 41/41 | Passes materially altered fixtures |
| Phase 1 mutation | 41/41 killed | Weak mutations and unsafe classification |
| Independent checks | 27/27 | Incomplete independent model |
| SHA256SUMS | 27/27 match | Incomplete coverage enforcement |
| Three-mode execution | 15/15 successful | Actual raw stdout identical |
| F6 decision trees | 202 | Mathematically correct |
| F5/F7 threshold sweeps | 18/14 rows | Mathematically correct |

## P0 — Blocking soundness and verification defects

### P0-01. An unverified claim can certify an arbitrary theorem

**Location:** `n0sys/adjudicate.py:495-516`, `n0sys/graph.py:383-390`, `n0sys/verify_phase1.py:991-1001`.

A supporting premise that is merely `claimed` and adjudicates to `abstain_incomplete_closure` is explicitly accepted as sufficient proof.

**Reproduced counterexample**

1. Insert claimed node S with statement `"guess"`.
2. Insert claimed node T with statement `"1=0"`.
3. Insert `S supports T`.
4. Promote T using that edge.

Observed results:

| Node | Status |
|---|---|
| S | `abstain_incomplete_closure` |
| Promoted T | `verified` |

No certificate, verified proof artifact or checked inference exists. Even a genuinely verified premise can support an unrelated conclusion because the inference itself is unchecked.

F1, F3 and the Phase 1 synthetic benchmarks rely on this permissive behavior.

**Exact fix:** Remove the claimed-premise exception. Require independently verified supporting premises and a checked inference witness binding those premises to the destination conclusion. If synthetic proof artifacts require special treatment, introduce an explicitly trusted fixture-only mechanism that cannot be used by ordinary graph callers.

### P0-02. Invalid transitive premises are ignored during certification

**Location:** `n0sys/adjudicate.py:509-516`, `792-851`, `540-715`.

The adjudicator traverses the full closure for conflicts and assumption checks, but only recursively adjudicates the sources explicitly listed in a support promotion. Other dependencies escape proof-status validation entirely.

**Reproduced counterexample**

Construct a valid exact-certificate node P and a forged-certificate node F. Append `P depends_on F`.

Observed:

- F returns `rejected_unsupported_promotion`.
- P returns `verified`.
- `verify_integrity()` returns `ok=True`.

A numerical dependency produces the same defect. I also reproduced a verified promotion whose original destination claim independently returned `rejected_incompatible_assumptions`.

**Exact fix:** Evaluate every effective proof dependency in topological order. Require verified premises throughout the dependency closure. Distinguish original claim references from proof premises, while still propagating their rejection, incompatibility and withdrawal states. Apply this validation to certificate-backed promotions too.

### P0-03. Certificate binding is controlled by the proof submitter

**Location:** `n0sys/graph.py:407-437`, `n0sys/adjudicate.py:550-575,620-649`, `n0sys/verge_adapter.py:522-549`.

The structured conclusion is supplied inside the proof alongside the certificate. It is never established independently from the original claim's content.

**Reproduced counterexample**

Create an original claim and promotion with statement:

```text
The exact Q_Schur threshold is 4
```

Supply the valid `9/2` certificate and the following proof binding:

```json
{"family":"Q_Schur","alpha_star":{"num":9,"den":2},"domain_tag":"Q_Schur"}
```

The real reference adapter returns `verified`, including when the original claim payload independently specifies threshold 4.

The same path also accepts an original `claim_node_id` from a different domain if its subject and statement match.

Content addressing preserves the submitted inconsistency.

**Exact fix:** Make the typed conclusion an authoritative field of the original claim, included in its content ID. Require promoted nodes, referenced claims and verified certificate conclusions to agree on the complete typed conclusion, domain and required assumptions. Derive the displayed mathematical statement from that conclusion or explicitly exclude unrestricted prose from certified status. Bind the selected verifier to a registered verifier identity.

### P0-04. Certificate family and normalization restrictions can be bypassed

**Location:** `n0sys/verge_adapter.py:349-352,473-520,730-754`.

The reference backend checks canonical matrices only when the family name appears in its registry. Unknown families fall through successfully. Registered family assumptions and domain requirements are also controlled by certificate declarations.

I reproduced all three F4 incompatibility controls becoming `verified` through small in-memory variations.

| F4 control | Change | Result |
|---|---|---|
| `N_c1` | Remove the certificate's assumptions | `verified` |
| `N_c2` | Relabel the certificate and binding to the incompatible domain | `verified` |
| `N_c3` | Rename the rescaled certificate's family and binding to an unregistered family | `verified` |

The original arithmetic remains unchanged.

**Exact fix:** Reject unknown families in the reference backend. For registered families, require canonical matrix identity, registered domain and mandatory normalization predicates independently of supplied labels. For generic pencils, bind their complete canonical mathematical specification to the claim.

### P0-05. Conditional and incompatible non-proof edges affect unconditional verdicts

**Location:** `n0sys/graph.py:480-535`, `n0sys/adjudicate.py:757-775,830-849,878-958`.

`assumptions_required` is enforced for proof edges but ignored for recorded transfers and conflict edges. Conflict-source domain and assumption compatibility are ignored too.

**Reproduced counterexamples**

- Two verified nodes connected by `transfers_to` requiring an additional hypothesis absent from both endpoints still produce a `verified` transfer.
- A refuter from an unrelated domain, carrying additional hypotheses and unmet edge requirements, unconditionally refutes its target.
- An incompatible counteredge can make an otherwise uncontested withdrawal appear contested.

This violates the stated query-time fail-closed treatment of non-proof edges.

**Exact fix:** Define and enforce edge applicability against the query's assumption environment and domain before conflict resolution or transfer certification. Require an explicit compatible mapping for cross-domain evidence. Evaluate counteredges under the same applicability rules.

### P0-06. Tampered records can disappear from adjudication before integrity verification

**Location:** `n0sys/graph.py:131-159`, `n0sys/adjudicate.py:328-340,388-397,757-775`.

The graph exposes stored records directly. Adjudication filters edges using their current kind and endpoints before validating their content addresses.

**Reproduced counterexample**

A valid certified claim is refuted by a stored `retracts` edge. Alter that returned edge's `edge_kind` using the same `object.__setattr__` technique employed by the repository's tamper tests.

| Operation | Result |
|---|---|
| Before tampering | `refuted` |
| After changing edge kind to an unknown kind | `verified` |
| `verify_integrity()` | `ok=False` |

The query should have raised `integrity_violation`.

Additionally, tampering with a refuting node's payload does not prevent its conflict edge from deciding the query.

**Exact fix:** Validate the graph snapshot before filtering records, including conflict endpoints and promotion annotations. Use immutable internal records and defensive public accessors. Ensure queries reject invalid snapshots consistently, including self-consistent records with invalid insertion history.

### P0-07. A JSON `null` receipt bypasses R4 receipt verification

**Location:** `n0sys/run_r4.py:720-741,764-783`.

A successfully parsed JSON `null` results in `receipt is None`. Neither receipt validation block runs, and no problem is recorded.

**Reproduced counterexample**

With the actual valid manifest and a successful fresh gate result, substitute the in-memory receipt content:

```json
null
```

`_check_mode()` returns exit code 0, `problems=[]` and `ok=true`.

Other non-object JSON values can instead cause an uncaught exception at `receipt.items()`.

**Exact fix:** Require the parsed receipt to be a dictionary with the exact expected schema. Reject null, scalars, arrays, duplicate keys and malformed nested structures. Reconstruct the complete expected receipt from the fresh report and manifest, then compare the entire canonical object.

### P0-08. Both mutation harnesses count unexpected exceptions as kills

**Location:** `n0sys/verify_phase0.py:3453-3469`, `n0sys/mutate_phase0.py:156-174`, `n0sys/verify_phase1.py:1760-1777`, `n0sys/mutate_phase1.py:130-157`.

Phase 0 converts unexpected exceptions into ordinary failed check IDs. Phase 1 explicitly includes `ERROR` lines in the list of failed checks eligible for kills.

**Reproduced counterexample**

Injected an unconditional `RuntimeError("probe")` into a targeted check in each verifier.

| Harness | Verifier output | Classification |
|---|---|---|
| Phase 0 | `FAIL chk_f1_build_guards :: unexpected RuntimeError: probe` | `killed` |
| Phase 1 | `ERROR chk_f5_build_clean RuntimeError: probe` | `killed` |

This invalidates the harness guarantee that unexpected execution errors cannot earn mutation credit.

I found **no unexpected exception among the 120 currently registered mutant executions**. The blocking defect is the demonstrated classification behavior.

**Exact fix:** Emit separate structured semantic-failure and unexpected-error records. Classify any unexpected error, malformed receipt or abnormal termination as a crash before evaluating kill attribution. Require the targeted check to have a genuine semantic failure.

## P1 — Material correctness, coverage and rigor defects

### P1-01. Reserved promotion metadata is accepted on ordinary nodes

**Location:** `n0sys/graph.py:256-270,315-320`, `n0sys/adjudicate.py:174-229,749-756`.

The reserved `_promotion` key is prohibited only when constructing a proven node. Closure traversal processes it regardless of node kind.

A claimed node containing `{"_promotion":{"promoted_from":["missing"]}}` passes graph integrity. Adding an uncontested withdrawal against it produces `rejected_unsupported_promotion` instead of `refuted`.

**Fix:** Reject caller-provided `_promotion` on every node kind. Only traverse validated, internally generated promotion metadata on proven nodes.

### P1-02. Degenerate conflict cycles and witness duplication are insufficiently handled

**Location:** `n0sys/graph.py:480-487`, `n0sys/adjudicate.py:765-775`.

A refuter can counter itself. A self-retraction on an otherwise active refuter changes its target from `refuted` to `abstain_unresolved_conflict`. The graph reports valid integrity.

For a mutual conflict, I obtained witness sequence numbers `[3,4,4]` because a touching edge was appended again as a counteredge.

The current policy also treats a counteredge as effective without examining whether that counteredge is itself defeated.

**Fix:** Reject conflict self-loops or specify their precise semantics. Define resolution for deeper counteredge chains and strongly connected conflict components. Deduplicate witnesses by edge ID and sort deterministically.

### P1-03. Duplicate support references cause exponential re-verification

**Location:** `n0sys/graph.py:329-337`, `n0sys/adjudicate.py:425-433,509-516`.

Duplicate support edge IDs are accepted. Five successive promotions, each listing its single support edge twice, caused 32 calls to the same underlying certificate verifier in one adjudication.

Shared diamond-shaped proof graphs exhibit similar redundant recursion. Sufficiently deep valid chains risk `RecursionError`.

**Fix:** Reject duplicate proof references, memoize results per node and query snapshot, and replace recursive proof evaluation with an iterative topological traversal.

### P1-04. Graph records and callback snapshots lack complete immutability

**Location:** `n0sys/schema.py:231-257,275-301`, `n0sys/graph.py:131-159,289-290`, `n0sys/adjudicate.py:643-672`.

Frozen dataclasses still contain mutable dictionaries and lists. Returned records and `content_dict()` expose nested graph state.

The callback arguments are defensive copies, which is good, but a callback holding an existing graph reference can append a withdrawal during verification. I reproduced the current query returning `verified` while the immediately following query returned `refuted`.

**Fix:** Use deeply immutable internal representations or private canonical bytes with defensive deserialization. Evaluate against a stable graph revision and reject or retry the entire query explicitly if the graph revision changes during verification.

### P1-05. Invalid inputs can corrupt sequence contiguity or escape structured errors

**Location:** `n0sys/schema.py:105-129,135-163`, `n0sys/graph.py:256-276,697-700`.

Examples reproduced:

- `assumptions=None` raises raw `TypeError`.
- `assumptions={}` and `assumptions=""` silently become empty assumptions.
- An integer payload containing `10**5000` passes initial validation but raises `ValueError` during canonical serialization under the current interpreter.
- That failed insertion consumes sequence number 1. The next valid node receives sequence number 2 and fails graph integrity.

`verify_integrity()` also does not compare `_seq` with the actual number of stored records.

**Fix:** Validate container types explicitly. Complete canonical serialization and ID derivation before committing the new sequence number. Convert supported input failures into structured graph errors. Check `_seq` against the complete record sequence during integrity replay.

### P1-06. Transfer provenance omits the target's proof closure

**Location:** `n0sys/adjudicate.py:894-903,935-958`, `n0sys/verify_phase0.py:2138-2154`.

A transfer result uses the source's closure hash and appends only the destination ID to its provenance. The target's dependencies, proof edges and promotion references are omitted even though target verification is mandatory.

Two transfers with different target proof contexts can therefore share the reported closure hash.

**Fix:** Build transfer provenance from the deduplicated union of both evaluated closures, with a defined deterministic ordering and hash. Verify the complete target and source provenance in the fixture suite.

### P1-07. Runner receipts are insufficiently bound to operations

**Location:** `n0sys/runner.py:159-194,341-349,397-449,454-479`.

I obtained identical complete receipts for two different valid certificates using proportional but different sharpness rays. The operation records only its key and status.

A custom adapter returning `{"status":"garbage"}` also produces a completed receipt containing that unrecognized status.

Duplicate node or query keys silently overwrite earlier mappings.

**Fix:** Include canonical task, certificate and relevant node-context digests in the receipt. Whitelist verifier outcomes, reject duplicate operation identifiers, and reject ambiguous query shapes containing both node and transfer instructions.

### P1-08. Phase 0 fixtures do not pin their actual query targets or intended distinguishing features

**Location:** `n0sys/verify_phase0.py:2100-2113,2123-2159,2212-2241`.

The verifier pins expected statuses by query key, but accepts substituted operands whenever they produce the same status.

The following in-memory changes all passed the 65-check suite together:

- Redirect F2's downstream D query to B.
- Remove the identical claim vocabulary from the Y side of F3.
- Redirect F4's zero-denominator query to its bad-ray node.

The corresponding checks no longer exercise the advertised cases.

**Fix:** Independently pin every query's node or transfer endpoints, expected verifier mode, certificate reference and witness requirements. Verify fixture-specific structural invariants, including F3's identical vocabulary and F2's actual transitive path.

### P1-09. The independent certificate checker omits witness and binding checks

**Location:** `n0sys/verify_phase0.py:605-632`, `n0sys/verge_adapter.py:453-469,522-549`.

Adding `ldl_hi={}` to the otherwise valid reference certificate produced:

- Independent checker — `verified`.
- Runtime verifier — `rejected`.

The independent implementation also omits direct checking of a supplied `structured_claim` context.

Additionally, the negative-pivot fixture fails first on its non-unit triangular factor. The ad hoc negative-pivot test fails reconstruction before reaching the pivot-sign check.

**Fix:** Independently validate optional upper-bound factorizations and structured claims. Add isolated negative controls with an entrywise-correct indefinite factorization, requiring the expected negative-pivot diagnostic.

### P1-10. F5 benchmark scores are disconnected from graph payload scores

**Location:** `n0sys/verify_phase1.py:1158-1245,1278-1326`, `n0sys/independent_checks.py:605-713`, `fixtures/F5_singleton_vs_contested_72.json:1`.

The verifier checks benchmark metadata but never binds each confidence value to its corresponding proven node's payload.

I replaced `weak_00_proven`'s entire payload with `{}`. Both Phase 1 verification implementations still passed.

Other accepted deviations included an empty pair identifier, an incorrect `expected.weak_count`, and a refuting edge sourced from an unrelated weak claim instead of its designated winner.

The primary F5 sweep also constructs literal score arrays instead of deriving them from the fixture.

**Fix:** Require a bijection between the benchmark records, graph steps, proof references and queries. Validate each payload's exact rational confidence, chain identity, role and conflict topology. Derive every sweep operand from those validated records and compare all declared summary fields.

### P1-11. F7 accepts malformed score payloads and duplicate query identifiers

**Location:** `n0sys/verify_phase1.py:1333-1402`, `n0sys/independent_checks.py:1084-1103,1160-1186`.

I changed the numerator of the quarter-node payload from integer `1` to JSON boolean `true`. Both verifiers passed because direct Python dictionary equality treats `True` and `1` as equal.

Duplicating an F7 query key also passed. The primary verifier tracks queried nodes but never checks query-key uniqueness.

**Fix:** Run every rational field through the exact plain-integer parser. Validate query-key uniqueness, node-key uniqueness and complete one-to-one score coverage independently.

### P1-12. F6 permits duplicate worlds and altered topology

**Location:** `n0sys/verify_phase1.py:435-444,523-557,1444-1501`, `n0sys/independent_checks.py:848-910,1031-1062`.

The following altered fixture passed both verification implementations:

- Replace the four probe worlds with `[W0,W0,W2,W2]`.
- Empty both G1 and G2 query arrays.
- Move G2's withdrawal from A directly to B.

The four-entry count, observed features and 2–2 status split survive despite losing the advertised four distinct worlds and transitive G2 witness.

**Fix:** Require world IDs exactly `{0,1,2,3}`, unique and ordered. Pin complete node and edge endpoint identities, exact query sets, support-promotion references, feature tuples and expected metadata. Check graph integrity for every F6 graph.

### P1-13. F6's closure-hash distinction is confounded by unrelated identifiers

**Location:** `PHASE1_REPORT.md:62-71`, `fixtures/F6_pairwise_impossibility_G1_G2.json:1`, `n0sys/verify_phase1.py:509-519`, `n0sys/independent_checks.py:814-828`.

The report attributes distinct hashes to different upstream closure node sets caused by the retraction.

The actual logical proof closures are:

| Graph | Upstream roles |
|---|---|
| G1 | A, B, Bp |
| G2 | A, B, Bp |

C is excluded from both proof closures. Their IDs differ because locators, graph labels and promotion sequence numbers differ.

I appended the G2 withdrawal to an otherwise unchanged G1 instance. The verdict changed from `verified` to `refuted` while the dependency closure hash remained identical.

The pairwise impossibility result survives. The claimed causal interpretation of the hash does not.

**Fix:** Construct matched graphs with identical shared records and append the withdrawal after promotion. Report the unchanged proof-closure hash. If conflict-sensitive addressing is required, define a separate hash covering the relevant conflict evidence.

### P1-14. The independent adjudicator has fail-open proof paths

**Location:** `n0sys/independent_checks.py:162-275,431-474,737-766,1160-1186`.

The independent model silently drops nonexistent support references during construction. It then returns `verified` after an empty support loop. Its fallback for other proof kinds also returns `verified`.

I directly reproduced independent verification of a proven node whose support proof contained `edge_ids=[]`.

The model additionally omits required-assumption checks, complete promotion assumption preservation and transfer incompatibility checks. Its split-protocol count checks read expected metadata directly, and empty query collections can make model comparisons vacuous.

**Fix:** Implement a fail-closed independent builder with explicit supported proof kinds, nonempty unique references, complete assumption/domain checks and prediction of every declared status. Derive split counts by adjudicating the validated benchmark population.

### P1-15. Mutation coverage is dominated by expectation changes and trivial inversions

**Location:** `n0sys/verify_phase0.py:3536-3871`, `n0sys/verify_phase1.py:1581-1717`.

Of the 79 Phase 0 mutations, 64 modify the `EXPECT` table. Several Phase 1 mutations merely invert assertions or change expected constants.

Particularly weak examples:

- `mut_f6_probe_pairwise` at `verify_phase1.py:1634-1635` changes `t != first` to `t == first`. It fails on the first tuple being compared to itself.
- `mut_prose_gate_tamper` at `1713-1716` reverses the template-existence condition and fails before testing any tamper.
- `mut_engine_support_validity` at `1677-1680` changes the forged-premise setup expectation and never exercises downstream propagation.

These mutants have observable behavioral differences, but their kills provide little evidence that the intended semantic defect is detected.

**Fix:** Introduce mutations in the actual engine, independent algorithms, fixture operands and gate implementation. Require mutation-specific semantic witnesses. Retain expectation flips as a separately reported assertion-sensitivity campaign.

### P1-16. Phase 1 completeness ledgers accept duplicate execution

**Location:** `n0sys/verify_phase1.py:1563-1574,1757-1785`, `n0sys/independent_checks.py:1194-1207,1251-1279`.

Both use set equality, discarding multiplicity. I duplicated the first registered check in each suite.

| Suite | Executed checks | Exit |
|---|---:|---:|
| Phase 1 | 42 | 0 |
| Independent | 28 | 0 |

Furthermore, check IDs are appended only after successful execution. A genuine failed check therefore causes a secondary ledger failure, conflating execution completeness with success.

**Fix:** Record execution centrally before invoking each check. Require exact registry and execution multiplicities, reject duplicate identifiers, reset per-run state and compare the complete expected execution sequence.

### P1-17. R4 does not enforce complete inventory, raw-byte parity or authentic child receipts

**Location:** `n0sys/run_r4.py:163-185,188-202,210-220,489-529,631-635,693-763`.

Multiple related gate weaknesses exist.

- The manifest enumerates selected direct children only. Nested Python files, additional root files and unrecognized extensions are excluded.
- `R4_RECEIPT.json` is absent from the 27-entry manifest. It receives separate partial validation.
- Duplicate manifest paths overwrite earlier entries.
- `text=True` performs universal-newline normalization before purported byte comparison.
- Child receipt hashes are compared but never independently recomputed or checked against the expected tool schema and success fields.
- Several recorded receipt fields are never compared against their freshly generated counterparts.

I substituted consistent child output containing `{"gates_ok":false,"receipt_hash":"fake"}` with successful process exits. The gate accepted it.

**Fix:** Recursively inventory every regular deliverable with explicit, documented exclusions for generated sealing artifacts. Reject unexpected files, duplicate paths and symlinks. Capture subprocess output as bytes. Require exactly three specified mode executions per tool. Strictly parse, validate and recompute child receipts, then compare the complete regenerated top-level receipt.

### P1-18. The prose gate does not bind all substantive claims

**Location:** `n0sys/run_r4.py:319-335,342-455`, `n0sys/verify_phase1.py:1505-1531`.

The gate selects lines containing digits or a short list of status keywords. Other substantive claims can change freely.

I verified that each of these prose changes independently passed `prose_check_text()`:

- Replacing the independent-recomputation claim with a statement that no numbers were checked.
- Replacing the claim that the worlds differ only in global topology with a claim that they are locally distinguishable.
- Replacing the zero-cache statement with a claim that many caches exist.

The hardcoded templates also do not derive report values from the fresh verification results.

**Fix:** Generate the quantitative report from validated structured results. Bind the complete report, including explanatory claims and assumptions, to a reviewed template or independently maintained specification. Test changes to nonnumeric assertions as well as headline numbers.

## P2 — Clarity, wording and hygiene

### P2-01. Strict threshold boundary is misstated

**Location:** `PHASE1_REPORT.md:38-40`, `n0sys/verify_phase1.py:383-386`, `n0sys/run_r4.py:363`.

For acceptance when `score > tau`, accepting all weak singletons requires **`tau < 1/4`**. For acceptance when `score >= tau`, it requires `tau <= 1/4`.

The actual sweep handles equality correctly. Correct the prose, source comment and bound template.

### P2-02. Import-independence wording overstates implementation independence

**Location:** `INTERFACE_CONTRACT.md:155-159,262-265`, `n0sys/verify_phase0.py:1-18,48-55`, `n0sys/verify_phase1.py:3-7`, `n0sys/independent_checks.py:41-44`, `PHASE1_REPORT.md:5-9`.

`verify_phase0.py` imports the runtime engine. It also directly manipulates private graph state in its tamper tests despite claiming exclusive public-API use.

`independent_checks.py` genuinely has no project runtime imports when executed directly. However, its rational parser has an identical executable AST to the Phase 0 parser. Several Phase 0 arithmetic helpers also have identical executable ASTs to runtime implementations.

Use precise wording distinguishing runtime import independence, separate implementations and independently derived mathematics. Remove unconditional zero-shared-code claims.

### P2-03. The interface documentation is stale and internally inconsistent

**Location:** `INTERFACE_CONTRACT.md:30,96-116,213-223`, `docs/PHASE0_SCHEMA.md:28-39,96-100,155-168`.

The contract allows arbitrary JSON payloads while graph insertion requires objects. The documented exact-certificate proof omits the mandatory `claim` binding. The documentation describes a two-argument attempt followed by fallback, whereas runtime dispatch performs signature binding before one invocation.

Update the authoritative schema and examples to match the actual accepted inputs, verifier protocol and promotion requirements.

### P2-04. Cleanliness scanning misses qualifying tokens

**Location:** `n0sys/run_r4.py:83-93,273-312,472-481`.

The internal-ID detector examines only the first regex match per line. A line containing `SHA-256 ABC-123` passes because the first token is allowlisted.

The scanner also omits generated receipts and selected non-deliverable files. Its description mentions AST folding, but the implementation scans raw lines.

Use `finditer`, scan the complete inventory and decoded JSON strings, and check cache directories from the repository root. Both literal `/home/` and `/Users/` paths were correctly detected in my direct tests.

### P2-05. Public fixture status helper loses verifier-specific outcomes

**Location:** `fixtures/known_answers.py:289-297`, `fixtures/F4_verge_schur_9_2.json:1`.

`expected_node_statuses()` maps results by node ID. F4 queries the same node with and without a verifier, so the later abstention overwrites the verified expectation.

I reproduced the helper returning `abstain_incomplete_closure` for `N_a`.

Key expectations by query ID or by `(node_id, verifier_mode)`.

## Verified strengths

- **Exact Schur mathematics.** Independently confirmed the determinant \(2\alpha-9\), sharp boundary \(9/2\), rank-two boundary matrix, LDL pivots \(9/2,16/9,0\), and ray \((2,5,4)\) with quadratic form \(4\alpha-18\). The stated mathematical optimum is correct.
- **Exact F5 sweep.** All 18 recorded rows agree with independent rational recomputation. Zero separating thresholds exist, and the maximum valid-singleton count while correctly arbitrating all contested pairs is 20.
- **Exact F7 sweep.** All 14 recorded rows agree with independent recomputation. No tested threshold convention achieves 3/3.
- **Exact F6 enumeration.** With early stopping, repeated probes, two probe choices and two observation outcomes, the syntactic decision-tree count satisfies

  \[
  T_0=2,\qquad T_d=2+2T_{d-1}^{\,2}.
  \]

  Hence \(T_1=10\) and \(T_2=202\). My separate enumeration produced 202 distinct trees. All four supplied worlds have identical restricted observations and a 2–2 verdict split, giving an exact maximum accuracy of \(1/2\). The implementation genuinely enumerates the trees. The hardcoded 202 is an assertion on the generated count.
- **Direct counteredge handling.** All four combinations of `refutes` and `retracts` as targeting and countering edges produced unresolved conflict for a sole countered refuter. Adding a second uncontested refuter correctly produced `refuted` in every combination.
- **Proof-cycle prevention.** Ordinary dependency cycles and cycles through legitimate promotion ancestry are detected by the insertion and query-time checks.
- **Direct proof guards.** Numerical observations and refutation records cannot serve directly as support-promotion premises. Direct assumption dropping and unmet proof-edge requirements are rejected.
- **Verifier invocation.** Signature-based arity dispatch prevents a silent retry after a verifier raises `TypeError`. Ordinary callback argument mutation does not alter stored certificate data.
- **Serialization and arithmetic.** All seven supplied JSON fixtures are canonical and free of duplicate JSON object keys. An independent AST scan of all 14 Python files found zero bare asserts, floating-point or complex literals, direct floating-point or complex constructor calls, and true-division operations.
- **Reproducibility.** All 15 actual tool/mode executions returned zero, emitted empty stderr and produced genuinely byte-identical raw stdout within each tool. All child receipt hashes independently recomputed correctly.
- **Current snapshot hygiene.** All 27 listed manifest hashes match. No bytecode caches, literal absolute home paths or matching unallowlisted tracking-ID tokens were found in the supplied snapshot.
- **Discovery scope.** `README.md:18-20,30-44` correctly identifies the matched-budget discovery experiment as proposed and unexecuted. The supplied synthetic results provide no independent discovery evidence.

**Release recommendation:** Block acceptance. The exact mathematical controls are substantially correct, but the engine currently permits unsupported certification, the independent model contains fail-open paths, and the mutation and receipt gates accept demonstrated invalid outcomes. These defects require correction before the R4 seal can support a soundness claim.
