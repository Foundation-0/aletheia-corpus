# n0sys Phase 0 — Evidence Graph Schema & Query-Time Adjudication

Owner module set: `n0sys/__init__.py`, `n0sys/schema.py`, `n0sys/graph.py`,
`n0sys/adjudicate.py`. Pure Python standard library only. This document is the
authoritative spec for the wire formats and invariants; it conforms to
`INTERFACE_CONTRACT.md` v0.1.0.

## 1. Canonical serialization and content addressing

- Canonical JSON: `json.dumps(obj, sort_keys=True, separators=(",", ":"),
  ensure_ascii=True)`, encoded UTF-8.
- Content ID: `hashlib.sha256(canonical_bytes).hexdigest()` (lowercase hex,
  64 chars).
- `SCHEMA_VERSION = "0.1.0"` (in `n0sys/schema.py`); every node, edge and
  certificate record carries `schema_version`.
- `node_id` / `edge_id` are derived over the canonical JSON of **all other
  fields, including `schema_version` and `seq`** (seq is assigned before ID
  derivation). Independent recomputation:
  `sha256_hex(canonical_json(node.content_dict())) == node.node_id`.

## 2. ClaimNode fields

`node_id, kind, source_rev, locator, subject, statement, assumptions,
domain_tag, payload, seq` (+ `schema_version` in the wire dict).

- `kind`: `claimed | proven_under_assumptions | numerical_observation |
  refutation`.
- `assumptions`: tuple of structured assumption predicates (pure JSON values,
  recommended canonical JSON objects), deduplicated and sorted by canonical
  predicate form. Predicates are **deep-copied at ingestion**
  (`canonical_assumptions`), so stored records never alias caller-owned data:
  mutating a caller's assumptions list after `add_node`/`add_edge` cannot
  silently mutate stored records. Subset checks compare canonical forms
  (`assumptions_subset(a, b)` <=> `keys(a) <= keys(b)`). `to_dict()` also
  returns deep copies, so mutating a serialized result cannot touch stored
  state either.
- `payload`: pure JSON data only. Floats, complex values, tuples, sets,
  bytes and non-string keys are rejected at insertion (`invalid_json`).
  Statement and payload text is inert data, never executed.
- `source_rev`, `locator`, `subject`, `statement`, `domain_tag` must be
  non-empty strings. `seq` is a single global monotonic counter shared by
  nodes and edges (contiguous from 1).

## 3. EvidenceEdge fields

`edge_id, edge_kind, src_id, dst_id, source_rev, locator, scope,
assumptions_required, dependency_closure_hash, seq` (+ `schema_version`).

- `edge_kind`: `supports | refutes | retracts | depends_on | transfers_to`.
- Direction semantics: `depends_on src->dst` means src depends on dst;
  `supports src->dst` means src supports dst (equivalently, dst depends on
  src). Upstream traversal follows both: from node X, `depends_on` edges with
  `src_id == X` lead upstream to `dst_id`; `supports` edges with
  `dst_id == X` lead upstream to `src_id`.
- `dependency_closure_hash` = `sha256_hex(canonical_json(sorted(node_ids)))`
  over the transitive upstream proof-dependency closure of `src_id`
  **including `src_id` itself**, computed **pre-insertion** (over the edge set
  present before the new edge is added). It therefore encodes the global
  upstream context at insertion time; two edges from the same src inserted at
  different contexts hash differently.

## 4. Graph invariants (`EvidenceGraph`, `n0sys/graph.py`)

- **Append-only.** No update/delete methods exist; records are frozen
  dataclasses, and all caller-owned data (payloads, assumption predicates,
  proof witnesses) is deep-copied at ingestion so stored records never alias
  caller data (adversarial finding seq-28). Retractions/conflicts append new
  `refutation` nodes and
  `retracts`/`refutes` edges. Any tampering with stored fields is detected:
  `verify_node` / `verify_edge` re-derive content addresses and raise
  `GraphInvariantError("integrity_violation")`; `verify_integrity()` re-derives
  every ID, replays every edge's `dependency_closure_hash` in seq order,
  re-checks seq contiguity, proof-DAG acyclicity, assumption guards and
  promotion annotations, and returns
  `{"ok": bool, "violation_count": int, "violations": [...]}`.
- **Acyclic proof dependencies.** `depends_on`/`supports` edges (including
  self-loops) must keep the proof-dependency DAG acyclic; violations raise
  `GraphInvariantError("proof_cycle")`. `transfers_to` edges are non-proof
  hypothesis edges: cycles are recordable but they are never traversed as
  proof and never promoted.
- **Assumption-compatibility guard (write-time).** A `supports` edge requires
  `assumptions(src)` subset-of `assumptions(dst)`; a `depends_on` edge requires
  `assumptions(dst)` subset-of `assumptions(src)`. Violations raise
  `GraphInvariantError("incompatible_assumptions")` — silent hypothesis
  dropping (e.g. `{H1,H2} -> {H1}`, or conditional -> unconditional) is
  impossible via proof edges. `transfers_to`/`refutes`/`retracts` are recorded
  without this guard; the adjudicator fails closed on them at query time.
- **Fail-closed promotion (write-time).** `add_node(kind=
  "proven_under_assumptions", ...)` requires a `proof` witness, otherwise
  raises `GraphInvariantError("unsupported_promotion")`:
  - `proof={"kind": "support_edges", "edge_ids": [...]}` — every edge must
    already exist and be a `supports` edge whose `dst` node carries the
    identical `subject` and `statement`; the new node's assumptions must be a
    superset of both endpoint nodes' assumptions (else
    `promotion_statement_mismatch` / `incompatible_assumptions`).
  - `proof={"kind": "exact_certificate", "certificate": {...},
    "verifier": "name", "claim_node_id": optional}` — an independently
    checkable exact certificate; if `claim_node_id` is given it must carry the
    identical subject/statement with assumptions preserved. The graph records
    the certificate; the adjudicator re-verifies it at query time.
  - The annotation is stored under the reserved payload key `_promotion`
    (`{"proof": ..., "promoted_from": [...]}`) and is part of the content
    address.
  - Claim-first workflow: create the `claimed` node, then the proof artifact
    node, then the `supports` edge, then the `proven_under_assumptions` node
    referencing the edge.

## 5. Query-time adjudication (`n0sys/adjudicate.py`)

Read-only; adjudication never mutates the graph (verify with
`graph.to_json()` before/after). All touched records are integrity-verified;
tampering raises `integrity_violation`.

- `dependency_closure(graph, node_id) -> ClosureResult`: full transitive
  upstream proof-DAG closure (depends_on/supports), **extended through
  `_promotion` references** (promoted_from nodes and support-edge sources), so
  refutations anywhere upstream — including inside a promotion's proof —
  propagate. `ClosureResult` carries `node_ids`, `edge_ids`,
  `dependency_closure_hash` (same sorted-node-list format as edges) and
  `problems` (unresolvable references, reported instead of raised).
- `adjudicate_node(graph, node_id, certificate_verifier=None) ->
  AdjudicationResult`. Precedence (fail-closed throughout):
  1. unresolvable promotion references -> `rejected_unsupported_promotion`;
  2. any active `refutes`/`retracts` edge whose **dst** lies in the transitive
     closure -> `refuted` (withdrawal propagates transitively), with all
     conflict edges touching the closure as `conflict_witnesses`; if the
     refuting source is itself counter-retracted ->
     `abstain_unresolved_conflict`;
  3. assumption-guard violations on closure proof edges, or a recorded
     incoming `transfers_to` whose src domain_tag differs or whose src
     assumptions are not a subset of the node's ->
     `rejected_incompatible_assumptions` (lexical overlap is never
     compatibility);
  4. proof status by kind: `proven_under_assumptions` nodes are re-validated
     at query time (support edges re-checked; certificates re-verified) ->
     `verified` / `rejected_unsupported_promotion` /
     `rejected_incompatible_assumptions` / `abstain_incomplete_closure`
     (certificate present but no verifier supplied); `claimed` and
     `numerical_observation` nodes **never** adjudicate to `verified`
     (promotion is an explicit append-only act) ->
     `abstain_incomplete_closure`; `refutation` nodes abstain (their argument
     is not machine-verified here).
- `adjudicate_transfer(graph, src_id, dst_id, certificate_verifier=None)`:
  read-only evaluation of a proposed transfer. Refuted source or target ->
  `refuted`; source not `verified` -> `rejected_unsupported_promotion`;
  domain_tag mismatch or src assumptions not a subset of dst assumptions ->
  `rejected_incompatible_assumptions` (even with identical surface
  vocabulary). **Fail-closed target gate (adversarial finding seq-27,
  ruled by lead):** the transfer adjudicates to `verified` ONLY when the
  target node itself adjudicates to `verified`. A target adjudicating
  `rejected_*` propagates that status; any other non-verified target status
  (`abstain_*`, e.g. unresolved conflict or a plain unproven claim) yields
  `abstain_incomplete_closure`. A transfer into a conflicted, rejected or
  unproven target is never verified.
- `certificate_verifier` protocol: `callable(certificate_dict[, node_dict])`
  (two-arg call attempted first, one-arg fallback) returning `True` /
  `False` / the string `"incompatible_assumptions"` (or
  `"rejected_incompatible_assumptions"`) / a dict with a `status` field
  (`"verified"`, `"rejected"`, `"rejected_incompatible_assumptions"`).
  Before calling it, the adjudicator generically checks the certificate's
  declared fields and **fails closed on malformed ones** (adversarial
  finding seq-29): a present `domain_tag` that is not a string, a present
  `assumptions` that is not a list, or assumption entries that are not JSON
  objects all yield `rejected_incompatible_assumptions` BEFORE any verifier
  call (a lenient verifier can never launder a malformed certificate into
  `verified`). Well-typed mismatches (domain_tag unequal, assumptions not a
  subset of the node's) also yield `rejected_incompatible_assumptions`;
  absent fields defer to the verifier.
- `AdjudicationResult` wire dict (`to_dict()`, and dict-style access
  `result["status"]`, `result.get(...)`, `result.keys()`) has EXACTLY six
  fields: `status`, `verdict` (`supported` for `verified`; `rejected` for
  `refuted`/`rejected_*`; `abstain` for `abstain_*`), `provenance_chain`
  (node_id/edge_id strings of the closure ordered by (seq, id)),
  `conflict_witnesses` (edge records), `dependency_closure_hash` (recomputed
  at query time), `query_node_id`. A diagnostic `reasons` tuple is available
  as an attribute and via `to_full_dict()`.

## 6. Statuses

`verified | refuted | rejected_incompatible_assumptions |
rejected_unsupported_promotion | abstain_incomplete_closure |
abstain_unresolved_conflict` — default is always fail-closed: abstain or
reject, never promote.

## 7. Hygiene

Pure stdlib; zero floating-point literals/calls, zero complex, zero assert
statements, zero true-division operator, zero home paths, zero internal
tracking IDs or vendor names in these files; run with
`PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` so no bytecode caches are
written.
