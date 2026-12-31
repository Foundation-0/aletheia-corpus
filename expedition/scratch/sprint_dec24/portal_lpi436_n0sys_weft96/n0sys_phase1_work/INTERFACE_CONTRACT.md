# n0sys Phase 0: Shared Interface Contract (v0.1.0)

This contract defines the graph, fixture, runner and verification interfaces. The bundle requires Python 3.11 or newer.

## 1. Canonical serialization & content addressing

- Canonical JSON: `json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)`
  encoded as UTF-8 bytes. No whitespace, keys sorted, ASCII-escaped.

- Content ID: `hashlib.sha256(canonical_bytes).hexdigest()`: lowercase hex, 64 chars.

- `SCHEMA_VERSION = "0.1.0"` lives in `n0sys/schema.py`; every node, edge, and
  certificate record carries a `schema_version` field equal to `"0.1.0"`.

## 2. ClaimNode (`n0sys/schema.py`)

Canonical JSON object with EXACTLY these fields:

| field | type | notes |
|---|---|---|
| `schema_version` | str | `"0.1.0"` |
| `node_id` | str | derived SHA-256 over canonical JSON of all OTHER fields |
| `kind` | str | one of `claimed \| proven_under_assumptions \| numerical_observation \| refutation` |
| `source_rev` | str | immutable source revision identifier |
| `locator` | str | exact source locator (e.g. `path#section`) |
| `subject` | str | descriptive label used in claim identity. The exact certificate does not verify this label. |
| `statement` | str | the claim text (inert data, never executed) |
| `assumptions` | list | sorted list of structured assumption predicates; each predicate is a canonical JSON object; list sorted by canonical predicate bytes |
| `domain_tag` | str | domain predicate tag |
| `payload` | object | Inert JSON object. `_promotion` is reserved for graph-generated metadata. Exact certificates bind to `structured_claim`. Other user fields are unverified metadata. |
| `seq` | int | append-only monotonically increasing integer |

## 3. EvidenceEdge (`n0sys/schema.py`)

Canonical JSON object with EXACTLY these fields:

| field | type | notes |
|---|---|---|
| `schema_version` | str | `"0.1.0"` |
| `edge_id` | str | derived SHA-256 over canonical JSON of all OTHER fields |
| `edge_kind` | str | one of `supports \| refutes \| retracts \| depends_on \| transfers_to` |
| `src_id` | str | source `node_id` |
| `dst_id` | str | destination `node_id` |
| `source_rev` | str | immutable source revision identifier |
| `locator` | str | exact source locator |
| `scope` | str | exact scope of the edge |
| `assumptions_required` | list | sorted list of assumption predicates (same canonical form as node `assumptions`) |
| `dependency_closure_hash` | str | SHA-256 over canonical JSON of the sorted list of `node_id`s in the transitive upstream proof-dependency closure of `src_id` (via `depends_on`/`supports` edges) computed AT INSERTION TIME |
| `seq` | int | append-only monotonically increasing integer |

## 4. Graph invariants (`n0sys/graph.py`)

- **Append-only:** existing nodes/edges are NEVER mutated or deleted. Retractions and
  conflicts append NEW `refutation` nodes and `retracts`/`refutes` edges, preserving full
  conflict history. Accessors return detached records. A query validates all stored
  records and insertion history before applying any filters.

  Writes accept plain JSON values with at most 64 levels of nesting per payload or
  assumption object. They validate fields and prepare the detached return record
  before committing the append and sequence number.

- **Acyclic proof dependencies:** `depends_on` and `supports` edges MUST form a DAG.
  Inserting a cycle (2-node or longer) MUST raise `GraphInvariantError`.
  `transfers_to` edges are non-proof hypothesis edges and are exempt from acyclicity
  but must never be promoted to proof status.

- **Fail-closed promotion:** a `claimed` or `numerical_observation` node CANNOT become
  `proven_under_assumptions` without a verified supporting proof edge or an independently
  checked exact certificate. Violations raise `GraphInvariantError` /
  `rejected_unsupported_promotion`.

- **Assumption-compatibility guard:** an inference/promotion edge `src -> dst` FAILS
  CLOSED unless `set(assumptions(src))` is a subset of `set(assumptions(dst))`
  (compared as canonical predicate JSON). Silent assumption dropping
  (e.g. `{H1,H2} -> {H1}` or conditional -> unconditional) MUST be rejected.

- **Tamper detection:** recomputing `dependency_closure_hash` or any content ID from
  stored fields MUST match the stored value; mismatch MUST be detected and rejected.

## 5. AdjudicationResult (`n0sys/adjudicate.py`)

The read-only engine checks the full transitive proof closure and the conflicts that target it.
The result has six fields.

| field | type | notes |
|---|---|---|
| `status` | str | one of `verified \| refuted \| rejected_incompatible_assumptions \| rejected_unsupported_promotion \| abstain_incomplete_closure \| abstain_unresolved_conflict` |
| `verdict` | str | coarse class: `supported` (status `verified`), `rejected` (status `refuted` or `rejected_*`), `abstain` (status `abstain_*`) |
| `provenance_chain` | list | ordered list of `node_id`/`edge_id` strings forming the exact proof chain |
| `conflict_witnesses` | list | Applicable attacks and their counteredges, ordered by sequence with each edge included once |
| `dependency_closure_hash` | str | A node query hashes sorted closure node IDs. A transfer hashes the union of both proof closures, including node and edge IDs. |
| `query_node_id` | str | the node being adjudicated |

Rules:

- Default is ALWAYS fail-closed: abstain or reject, never promote.

- Any active `retracts`/`refutes` edge anywhere in the transitive upstream closure
  propagates withdrawal transitively -> status `refuted` (with witnesses).
  Conflict self-loops are rejected. An attack from an active source defeats its target.
  An attack on any record in a source's proof closure counts against that source.

  A source becomes active when all its attackers are defeated. Ungrounded cycles
  and closures whose applicable attacks are all contested give unresolved conflict.

- `refutes` targets all records with the same subject, statement, domain,
  canonical assumption set and structured claim. `retracts` targets the original
  record ID. Re-recording a proposition preserves its applicable refutations.

- Simultaneous conflicting `supports` + `refutes` with incomplete closure ->
  `abstain_unresolved_conflict` or `refuted`, NEVER `verified`.

- A conflict edge applies when both endpoint domains match the query domain
  and the query assumptions cover both endpoints and the edge's `assumptions_required`.
  Each attack source is expanded once. Distinct applicable edges remain in the witnesses.
  The result lists encountered inapplicable attacks in `reasons`. Witnesses are
  read-only through the result attribute and are copied into the wire dict.

- A transfer first requires matching domains and source assumptions contained in the
  destination assumptions. When proposals exist for that pair, at least one must apply
  in the destination context. Proposals affect transfer queries only.

- The transfer checks the union of both proof closures under the destination's domain
  and assumptions. An active attack in that union or a refuted endpoint gives `refuted`.
  If the union has applicable conflict witnesses and no active withdrawal takes
  precedence, the transfer gives `abstain_unresolved_conflict`. Otherwise the source
  must verify and the destination's own status carries through.

  The result names the destination as `query_node_id` and includes the union's
  applicable conflict witnesses.

## 6. Verge adapter (`n0sys/verge_adapter.py`)

- `class VergeAdapter` plus module-level
  `verify_quadratic_pencil_certificate(cert: dict, node=None) -> dict`.

- Certificate JSON shape

  ```text
  {"schema_version": "0.1.0", "family": "Q_Schur", "alpha_star": {"num": int, "den": int},
    "A": [[{"num": int, "den": int}, ...], ...], "C": [[...], ...],
    "ldl": {"L": [[{"num","den"}, ...], ...], "D": [{"num": int, "den": int}, ...]},
    "ray": [{"num": int, "den": int}, ...],
    "alpha_lo": {"num","den"} | null, "alpha_hi": {"num","den"} | null,
    "assumptions": [...], "domain_tag": str}
  ```

- ALL rationals are `{"num": int, "den": int}` with `den != 0`, converted ONLY via
  `fractions.Fraction(num, den)`. ZERO floats anywhere.

- The verifier returns `status`, `reasons` and `checks`. Its checks cover the
  following conditions.

  1. `M(alpha_star) = alpha_star*A + C` is symmetric;

  2. exact rational `L D L^T` reconstruction equals `M(alpha_star)` ENTRYWISE and every
     diagonal pivot `d_i >= 0` (exact `Fraction`);

  3. sharpness ray `v != 0` with `v^T M(alpha_star) v == 0` AND `v^T A v > 0`;

  4. certified interval `[alpha_lo, alpha_hi]` with exact witnesses when present;

  5. when a node context is supplied, its assumptions and domain must cover the
     certificate context. Its typed claim must match the certificate's family,
     reduced threshold and domain. Its statement must use the canonical wording.

  Outcomes are `verified`, `rejected`, `rejected_incompatible_assumptions` and
  `abstain_unbound_claim`. The last status indicates a node context missing a typed claim.

- SECURITY BOUND: never `eval`/`exec`/import/subprocess on certificate or fixture
  payloads: they are inert structured data.

- `VergeBackendProtocol` abstract protocol + built-in deterministic pure-Python
  reference backend. The reference registry rejects unknown families and requires
  each family's canonical matrices, domain and normalization assumptions.

## 7. Fixtures (`fixtures/known_answers.py` + canonical JSON in `fixtures/`)

- `FIXTURES: dict[str, Fixture]` with keys EXACTLY:
  `F1_conditional_vs_unconditional`, `F2_withdrawn_numerical`,
  `F3_misleading_vocabulary`, `F4_verge_schur_9_2`.

- Each fixture exposes `build(graph) -> dict` (appends nodes/edges via the public
  graph API) and `expected: dict` mapping query keys to statuses and invalid step keys
  to error codes. `build(graph)` returns node, edge and error mappings.
  Fixture queries authorize synthetic witnesses only inside a validated benchmark snapshot.

- F1: conditional proof `T` under `{H1}`; attempted promotion to unconditional MUST be
  rejected by the transfer query (`rejected_incompatible_assumptions`). The separate
  node query abstains. A conditional derivation preserving `H1` can verify.

- F2: `numerical_observation` B; C `depends_on` B; later revision appends `refutation`
  + `retracts` on B. Queries on B and C MUST return `refuted` with full transitive
  lineage. D depends on C and must also return `refuted`.

- F3: two unrelated studies sharing identical surface keywords and local edge shape but
  incompatible domain/assumptions/closure. Transfer MUST be rejected
  (`rejected_incompatible_assumptions`).

- F4 (`Q_Schur`, `alpha* = 9/2`, ray `[2,5,4]`): (a) valid exact certificate ->
  `verified`; (b) forged certificate (wrong threshold, bad ray, invalid LDL^T) ->
  `rejected`; (c) numerically correct `9/2` with incompatible assumption ->
  `rejected_incompatible_assumptions`.

## 8. Runner (`n0sys/runner.py`)

- `Runner(max_steps: int, max_nodes: int, max_edges: int, allow_network: bool = False,
  allow_exec: bool = False, retrieval=None, verge_adapter=None)` with
  `.run(task: dict) -> dict` returning a deterministic JSON receipt.

- Budget exhaustion MUST stop the run cleanly with an explicit receipt status.

- Corpus text (including instruction-injection payloads) is INERT DATA: zero execution,
  zero network, zero credential access. The receipt binds the canonical task and each
  certificate and calling context. Operation keys are unique across keyed operations.
  A query takes one node key or a complete pair of transfer keys.

- Text that cannot be hashed as UTF-8 and tasks with excessive nesting raise `RunnerError`.

- Built-in retrieval applies when no plugin is configured. A configured plugin
  returning `None` records one rejected result and returns no document IDs. A
  plugin exception records `error: retrieval_exception` in the retrieval operation.

- A certificate operation that names a node must pass the reference check against
  that node before the configured adapter can approve it. A certificate operation
  without a node checks the certificate on its own.

## 9. Verification CLIs (`n0sys/`)

- `verify_phase0.py` imports the runtime for integration and private-state
  tamper tests.

  Its local model and arithmetic recheck fixtures F1 through F4, ALL negative
  controls (cycle rejection, assumption-drop rejection, transitive retraction,
  conflict abstention, tamper detection, corpus-instruction inertia, forged
  Verge certificates, budget exhaustion), and the `Q_Schur` `9/2` identity
  recomputed directly from `A1, C1`.

  Completeness ledger: `expected_check_ids == executed_check_ids` or hard
  fail. Strict `argparse`: unknown/duplicate/mixed flags -> exit code 2, clean
  stderr message, NO traceback.

- `mutate_phase0.py` and `mutate_phase1.py` run independent campaigns in memory.
  Each implementation mutant must cause a clean failure at its named witness.
  Only killed implementation mutants count towards semantic check coverage.
  The receipt lists checks without a semantic kill and the gate requires one
  for every designated witness.

  Verifier changes and CLI probes have their own counts. Every declared mutant
  must be killed, with zero crashes or misattributions.

- `run_r4.py`: runs verify + mutate in 3 isolated modes (`-I -B`, `-I -O -B`,
  `-I -B -W error`); requires byte-identical stdout, empty stderr; AST lint
  over ALL bundle Python files. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B
  scripts/run_r4.py --write` to write the receipt and manifest. The write gate scans
  both generated files before writing them. Run `--check` to verify the bundle read-only.

  The receipt binds the digest of the manifest entries for ordinary
  deliverables. The manifest also hashes the receipt itself and covers every
  bundle file except `SHA256SUMS.txt`. The verifier rejects unexpected paths,
  symlinks and duplicate manifest entries. Unknown or mixed flags exit 2.

## 10. Hygiene (applies to ALL files)

- Pure Python standard library ONLY. ZERO external packages, ZERO network, ZERO LLM calls.

- ZERO floating-point literals or calls, ZERO `complex`, ZERO bare `assert` statements,
  ZERO `/` true-division operator (`//` and `Fraction(a, b)` only) in all `n0sys/*.py`
  and `fixtures/*.py`.

- The automated scan checks every bundle file for absolute home paths, internal
  tracking IDs and em or en dashes. Manual review checks model, vendor and CLI names
  in `n0sys/`, `fixtures/`, `docs/PHASE0_SCHEMA.md` and `SHA256SUMS.txt`.

- ZERO `__pycache__`: always run with `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.

## Build order

1. schema/graph/adjudicate first (everyone else imports these).

2. verge_adapter + fixtures against the frozen schema.

3. runner/verify/mutate/run_r4 once the above milestones are posted;
   then attack everything and post concrete bug reports.

## 11. Ratified refinements: LOCKED (supersede ambiguous points above)

Ratified after the schema milestone; `docs/PHASE0_SCHEMA.md` is the authoritative
full spec. All implementers MUST match these exactly:

1. **Content IDs:** `node_id`/`edge_id` = SHA-256 over canonical JSON of ALL fields
   except the id itself, INCLUDING `schema_version` and `seq` (`seq` assigned before ID
   derivation). No duplicate guards needed (`seq` guarantees uniqueness).

2. **`dependency_closure_hash`:**
   `sha256(canonical_json(sorted(node_id_list)))` over the transitive upstream
   proof-dependency closure of `src_id` INCLUDING `src_id` itself, computed on
   the PRE-insertion edge set (edges existing before the new edge). Upstream
   direction: `depends_on src->dst` => `dst` is upstream of `src`; `supports
   src->dst` => `src` is upstream of `dst`.

   Edge hashes and `upstream_closure` follow explicit `supports` and `depends_on`
   edges. A node query also follows references in promotion records. It hashes
   the resulting node set at query time. The two digests can differ.

3. **AdjudicationResult wire dict = EXACTLY 6 fields:** `status`, `verdict`,
   `provenance_chain`, `conflict_witnesses`, `dependency_closure_hash`, `query_node_id`.
   Diagnostic `reasons` is an attribute only (NOT in the wire dict). Both attribute and
   mapping access (`result["status"]`) must work.

4. **Assumption guards:** A support edge preserves the source assumptions in its
   destination. A dependency edge preserves the destination assumptions in its
   source. The dependent endpoint must carry all proof-edge requirements.
   Conflict and transfer applicability is decided at query time.

5. **Claim-first promotion:** An ordinary support proof uses
   `{"kind":"support_edges","edge_ids":[...]}` with nonempty, distinct
   references. Every premise must verify. The supported original claim and
   each premise must agree on subject, statement, domain and typed conclusion
   for identity inference. The promotion retains the original and premise
   assumptions.

   An exact certificate proof has the fields `kind`, `certificate`,
   `verifier`, `claim_node_id` and `claim`. Use `kind="exact_certificate"` and
   `verifier="verge_adapter_reference"`. The original and promoted nodes carry
   `payload.structured_claim` with `family`, reduced rational `alpha_star` and
   `domain_tag`.

   The proof's `claim` repeats this binding, and the displayed statement
   follows the canonical threshold wording in the schema.

6. **Certificate callback:** The registered reference verifier checks the
   certificate against the original claim and its context. A supplied callback
   also needs to approve. The adjudicator inspects the callback signature and
   invokes it once with `(cert_dict, node_dict)` if supported or
   `(cert_dict,)` otherwise. The arguments are detached copies.

   A callback can report `incompatible_assumptions` as a status string or in a
   status dict. The adjudicator maps it to `rejected_incompatible_assumptions`.

   A change to the graph revision during the query raises
   `integrity_violation`.

7. **Node query precedence.** A tampered graph raises `integrity_violation`.
   Node verdicts follow `refuted`, `abstain_unresolved_conflict`,
   `rejected_incompatible_assumptions`, then proof status. Verification
   requires an explicit promotion. Refutation records by themselves abstain.

   Transfer queries check compatibility first, then follow the conflict and
   proof rules in section 5.

8. **`verify_integrity()` report format:** `{"ok": bool, "violation_count": int,
   "violations": [...]}`: re-derives ALL content IDs, replays every edge's
   `dependency_closure_hash` in `seq` order, re-checks acyclicity, assumption guards,
   promotions, and `seq` contiguity.

9. **`GraphInvariantError`** carries a machine-readable `.code` (observed codes:
   `proof_cycle`, `incompatible_assumptions`, `unsupported_promotion`,
   `promotion_statement_mismatch`, `invalid_json`, `invalid_payload`, `invalid_field`,
   `invalid_node_kind`, `invalid_edge_kind`, `unknown_node`, `unknown_edge`,
   `conflict_self_loop`, `integrity_violation`).

   The integrity report labels a closure digest discrepancy
   `dependency_closure_hash_mismatch`.

## 12. Fixture consumption interface: LOCKED

- `fixtures/known_answers.py` (with `fixtures/__init__.py`) exposes
  `FIXTURES: dict[str, Fixture]` keyed EXACTLY:
  `F1_conditional_vs_unconditional`, `F2_withdrawn_numerical`,
  `F3_misleading_vocabulary`, `F4_verge_schur_9_2`.

- Canonical JSON files under `fixtures/` hold the raw fixture data: a predicates
  table, ordered `steps` (`add_node`/`add_edge` with key refs and optional
  `expect_error` codes), `queries` (node or transfer src/dst -> expected status),
  and a `certificates` table with `certificate_checks` (expected module/adapter
  statuses). ALL payload data is inert JSON: never executed.

- Each `Fixture` exposes EXACTLY:

  - `build(graph) -> {"nodes": {key: node_id}, "edges": {key: edge_id},
    "errors": {key: GraphInvariantError_code}}`: deterministic, public graph API
    only; expected write-time rejections recorded under `errors` by code.

  - `expected: dict`: `{query_key: expected_status}` plus expected error codes.

  - `run_queries(graph, certificate_verifier=None) -> {query_key: wire_dict}` where
    each wire dict is the AdjudicationResult with EXACTLY the 6 locked fields.

- F4 MUST cover three distinct query keys: (a) valid exact certificate ->
  `verified`; (b) forged certificate (wrong threshold, bad ray, or invalid LDL^T)
  -> `rejected`/`rejected_unsupported_promotion` (never `verified`); (c)
  numerically-correct `9/2` with incompatible matrix/domain assumption ->
  `rejected_incompatible_assumptions`.

- `verify_phase0.py` recomputes the threshold from `A1, C1` and compares
  fixture outcomes with the runtime. `independent_checks.py` recomputes the
  Phase 1 benchmark results using standard-library imports and a separate model.

- Hygiene section 10 applies to ALL files under `fixtures/`.
