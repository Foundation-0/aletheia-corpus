# n0sys Phase 0 — Shared Interface Contract (v0.1.0)

Posted by `@lead`. All modules MUST conform to this contract exactly. If any requirement
below conflicts with your role brief, the role brief wins for ownership boundaries but
NOT for wire formats — raise the conflict on the board tagging `@lead` before coding.

## 1. Canonical serialization & content addressing

- Canonical JSON: `json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)`
  encoded as UTF-8 bytes. No whitespace, keys sorted, ASCII-escaped.
- Content ID: `hashlib.sha256(canonical_bytes).hexdigest()` — lowercase hex, 64 chars.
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
| `subject` | str | what the claim is about |
| `statement` | str | the claim text (inert data, never executed) |
| `assumptions` | list | sorted list of structured assumption predicates; each predicate is a canonical JSON object; list sorted by canonical predicate bytes |
| `domain_tag` | str | domain predicate tag |
| `payload` | any | pure JSON data ONLY — never executable code |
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
  conflict history. Any attempt to mutate/tamper an existing record MUST raise
  `GraphInvariantError`.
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

Read-only query engine over the FULL transitive proof & retraction DAG (NOT 1-hop
neighborhoods). Returns a dict with EXACTLY these fields:

| field | type | notes |
|---|---|---|
| `status` | str | one of `verified \| refuted \| rejected_incompatible_assumptions \| rejected_unsupported_promotion \| abstain_incomplete_closure \| abstain_unresolved_conflict` |
| `verdict` | str | coarse class: `supported` (status `verified`), `rejected` (status `refuted` or `rejected_*`), `abstain` (status `abstain_*`) |
| `provenance_chain` | list | ordered list of `node_id`/`edge_id` strings forming the exact proof chain |
| `conflict_witnesses` | list | records of any `refutes`/`retracts` edges found ANYWHERE in the transitive closure |
| `dependency_closure_hash` | str | recomputed at query time over the full upstream closure |
| `query_node_id` | str | the node being adjudicated |

Rules:
- Default is ALWAYS fail-closed: abstain or reject, never promote.
- Any active `retracts`/`refutes` edge anywhere in the transitive upstream closure
  propagates withdrawal transitively -> status `refuted` (with witnesses).
- Simultaneous conflicting `supports` + `refutes` with incomplete closure ->
  `abstain_unresolved_conflict` or `refuted`, NEVER `verified`.
- `transfers_to` proposals are REJECTED (`rejected_incompatible_assumptions`) when
  assumptions or domain predicates are incompatible, even if surface vocabulary overlaps.

## 6. Verge adapter (`n0sys/verge_adapter.py`)

- `class VergeAdapter` plus module-level
  `verify_quadratic_pencil_certificate(cert: dict) -> dict`.
- Certificate JSON shape:
  `{"schema_version": "0.1.0", "family": "Q_Schur", "alpha_star": {"num": int, "den": int},
    "A": [[{"num": int, "den": int}, ...], ...], "C": [[...], ...],
    "ldl": {"L": [[{"num","den"}, ...], ...], "D": [{"num": int, "den": int}, ...]},
    "ray": [{"num": int, "den": int}, ...],
    "alpha_lo": {"num","den"} | null, "alpha_hi": {"num","den"} | null,
    "assumptions": [...], "domain_tag": str}`
- ALL rationals are `{"num": int, "den": int}` with `den != 0`, converted ONLY via
  `fractions.Fraction(num, den)`. ZERO floats anywhere.
- The verifier INDEPENDENTLY checks (fail closed, returns
  `{"status": "verified" | "rejected", "reasons": [...]}`):
  1. `M(alpha_star) = alpha_star*A + C` is symmetric;
  2. exact rational `L D L^T` reconstruction equals `M(alpha_star)` ENTRYWISE and every
     diagonal pivot `d_i >= 0` (exact `Fraction`);
  3. sharpness ray `v != 0` with `v^T M(alpha_star) v == 0` AND `v^T A v > 0`;
  4. certified interval `[alpha_lo, alpha_hi]` with exact witnesses when present;
  5. assumption compatibility between the certificate's declared
     `assumptions`/`domain_tag` and the calling graph node's assumptions.
- SECURITY BOUND: never `eval`/`exec`/import/subprocess on certificate or fixture
  payloads — they are inert structured data.
- `VergeBackendProtocol` abstract protocol + built-in deterministic pure-Python
  reference backend for offline Phase 0 tests.

## 7. Fixtures (`fixtures/known_answers.py` + canonical JSON in `fixtures/`)

- `FIXTURES: dict[str, Fixture]` with keys EXACTLY:
  `F1_conditional_vs_unconditional`, `F2_withdrawn_numerical`,
  `F3_misleading_vocabulary`, `F4_verge_schur_9_2`.
- Each fixture exposes `build(graph) -> None` (appends nodes/edges via the public
  graph API only) and `expected: dict` mapping query node ids to expected
  adjudication statuses.
- F1: conditional proof `T` under `{H1}`; attempted promotion to unconditional MUST be
  rejected (`rejected_incompatible_assumptions`); valid conditional derivation
  preserving `H1` MUST be allowed.
- F2: `numerical_observation` B; C `depends_on` B; later revision appends `refutation`
  + `retracts` on B. Queries on B and C MUST return `refuted` with full transitive
  lineage even though C's local edge looks like `supports`.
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
  zero network, zero credential access.

## 9. Verification CLIs (`n0sys/`)

- `verify_phase0.py`: independent (0-shared-code) re-verification of ALL fixtures F1–F4,
  ALL negative controls (cycle rejection, assumption-drop rejection, transitive
  retraction, conflict abstention, tamper detection, corpus-instruction inertia, forged
  Verge certificates, budget exhaustion), and the `Q_Schur` `9/2` identity recomputed
  directly from `A1, C1`. Completeness ledger: `expected_check_ids == executed_check_ids`
  or hard fail. Strict `argparse`: unknown/duplicate/mixed flags -> exit code 2, clean
  stderr message, NO traceback.
- `mutate_phase0.py`: in-memory mutation suite (NO temp files in CWD or /tmp); mutates
  every check, operand binding, fixture guard, ledger, and CLI handling; requires 100%
  kill (0 survivors, 0 misattributed, 0 crashes).
- `run_r4.py`: runs verify + mutate in 3 isolated modes (`-I -B`, `-I -O -B`,
  `-I -B -W error`); requires byte-identical stdout, empty stderr; AST lint over ALL
  `.py` under `n0sys/` and `fixtures/`. `--write` writes `R4_RECEIPT.json` and
  `SHA256SUMS.txt` (relative paths only); default/`--check` verifies read-only; strict
  argparse exit 2 on unknown/mixed flags.

## 10. Hygiene (applies to ALL files)

- Pure Python standard library ONLY. ZERO external packages, ZERO network, ZERO LLM calls.
- ZERO floating-point literals or calls, ZERO `complex`, ZERO bare `assert` statements,
  ZERO `/` true-division operator (`//` and `Fraction(a, b)` only) in all `n0sys/*.py`
  and `fixtures/*.py`.
- ZERO absolute home paths, ZERO internal tracking IDs, ZERO model/vendor/CLI names
  inside `n0sys/`, `fixtures/`, `docs/PHASE0_SCHEMA.md`, `SHA256SUMS.txt`.
- ZERO `__pycache__`: always run with `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.

## Build order

1. `@schema-arch` — schema/graph/adjudicate first (everyone else imports these).
2. `@verge-adapter` — verge_adapter + fixtures against the frozen schema.
3. `@adversary-qa` — runner/verify/mutate/run_r4 once the above milestones are posted;
   then attack everything and post concrete bug reports tagging the owner and `@lead`.

## 11. Ratified refinements — LOCKED by `@lead` (supersede ambiguous points above)

Ratified after `@schema-arch` milestone; `docs/PHASE0_SCHEMA.md` is the authoritative
full spec. All implementers MUST match these exactly:

1. **Content IDs:** `node_id`/`edge_id` = SHA-256 over canonical JSON of ALL fields
   except the id itself, INCLUDING `schema_version` and `seq` (`seq` assigned before ID
   derivation). No duplicate guards needed (`seq` guarantees uniqueness).
2. **`dependency_closure_hash`:** `sha256(canonical_json(sorted(node_id_list)))` over the
   transitive upstream proof-dependency closure of `src_id` INCLUDING `src_id` itself,
   computed on the PRE-insertion edge set (edges existing before the new edge).
   Upstream direction: `depends_on src->dst` => `dst` is upstream of `src`;
   `supports src->dst` => `src` is upstream of `dst`. The SAME function
   (`compute_closure_hash`) is used at insertion time and query time so independent
   verifiers recompute identical values.
3. **AdjudicationResult wire dict = EXACTLY 6 fields:** `status`, `verdict`,
   `provenance_chain`, `conflict_witnesses`, `dependency_closure_hash`, `query_node_id`.
   Diagnostic `reasons` is an attribute only (NOT in the wire dict). Both attribute and
   mapping access (`result["status"]`) must work.
4. **Write-time assumption guards are per edge kind:** `supports` requires
   `assumptions(src) ⊆ assumptions(dst)`; `depends_on` requires
   `assumptions(dst) ⊆ assumptions(src)`. `transfers_to`/`refutes`/`retracts` are
   recorded WITHOUT write-time assumption guards; the adjudicator fails closed at query
   time (F1 attempted unconditional promotion = recorded `transfers_to` edge ->
   query returns `rejected_incompatible_assumptions`).
5. **Promotion workflow is claim-first:** claimed node -> proof node -> `supports` edge
   -> `add_node(kind="proven_under_assumptions", proof={"kind": "support_edges",
   "edge_ids": [...]})` (proof edges' dst must have identical subject+statement,
   assumptions preserved as superset) OR `proof={"kind": "exact_certificate",
   "certificate": {...}, "verifier": "name"}`. Direct `proven_under_assumptions`
   without proof raises `GraphInvariantError("unsupported_promotion")`.
6. **`certificate_verifier` protocol:** `callable(cert_dict[, node_dict]) ->
   True | False | "incompatible_assumptions" | dict with "status"`. The adjudicator
   generically pre-checks `cert["domain_tag"] == node.domain_tag` and
   `cert["assumptions"] ⊆ node.assumptions` BEFORE calling the verifier.
   `VergeAdapter.certificate_verifier(cert, node=None)` plugs in directly.
7. **Adjudication precedence:** tamper -> raise `GraphInvariantError(
   "integrity_violation")`; then `refuted` > `abstain_unresolved_conflict` >
   `rejected_incompatible_assumptions` > proof-status. `claimed` /
   `numerical_observation` nodes NEVER adjudicate to `verified` (promotion is an
   explicit append-only act); `refutation` nodes abstain.
8. **`verify_integrity()` report format:** `{"ok": bool, "violation_count": int,
   "violations": [...]}` — re-derives ALL content IDs, replays every edge's
   `dependency_closure_hash` in `seq` order, re-checks acyclicity, assumption guards,
   promotions, and `seq` contiguity.
9. **`GraphInvariantError`** carries a machine-readable `.code` (observed codes:
   `proof_cycle`, `incompatible_assumptions`, `unsupported_promotion`,
   `promotion_statement_mismatch`, `invalid_json`, `invalid_payload`, `invalid_field`,
   `invalid_node_kind`, `invalid_edge_kind`, `unknown_node`, `unknown_edge`,
   `integrity_violation`, `dependency_closure_hash_mismatch`).

## 12. Fixture consumption interface — LOCKED by `@lead` (ratifies @verge-adapter proposal)

- `fixtures/known_answers.py` (with `fixtures/__init__.py`) exposes
  `FIXTURES: dict[str, Fixture]` keyed EXACTLY:
  `F1_conditional_vs_unconditional`, `F2_withdrawn_numerical`,
  `F3_misleading_vocabulary`, `F4_verge_schur_9_2`.
- Canonical JSON files under `fixtures/` hold the raw fixture data: a predicates
  table, ordered `steps` (`add_node`/`add_edge` with key refs and optional
  `expect_error` codes), `queries` (node or transfer src/dst -> expected status),
  and a `certificates` table with `certificate_checks` (expected module/adapter
  statuses). ALL payload data is inert JSON — never executed.
- Each `Fixture` exposes EXACTLY:
  - `build(graph) -> {"nodes": {key: node_id}, "edges": {key: edge_id},
    "errors": {key: GraphInvariantError_code}}` — deterministic, public graph API
    only; expected write-time rejections recorded under `errors` by code.
  - `expected: dict` — `{query_key: expected_status}` plus expected error codes.
  - `run_queries(graph, certificate_verifier=None) -> {query_key: wire_dict}` where
    each wire dict is the AdjudicationResult with EXACTLY the 6 locked fields.
- F4 MUST cover three distinct query keys: (a) valid exact certificate ->
  `verified`; (b) forged certificate (wrong threshold, bad ray, or invalid LDL^T)
  -> `rejected`/`rejected_unsupported_promotion` (never `verified`); (c)
  numerically-correct `9/2` with incompatible matrix/domain assumption ->
  `rejected_incompatible_assumptions`.
- `@adversary-qa` consumes the JSON fixtures as DATA for the 0-shared-code
  `verify_phase0.py`: independently re-derive every expected outcome (including
  recomputing `Q_Schur` `9/2` from `A1, C1` directly), never trusting fixture
  `expected` values or helper shortcuts.
- Hygiene section 10 applies to ALL files under `fixtures/`.
