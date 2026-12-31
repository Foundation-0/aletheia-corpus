# n0sys Phase 0 Evidence Graph Schema & Query-Time Adjudication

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

- `assumptions`: tuple of structured assumption predicates (JSON objects),
  deduplicated and sorted by canonical predicate form. Predicates are
  **deep-copied at ingestion** (`canonical_assumptions`), so stored records
  never alias caller-owned data: mutating a caller's assumptions list after
  `add_node`/`add_edge` cannot silently mutate stored records.

  Subset checks compare canonical forms (`assumptions_subset(a, b)` <=>
  `keys(a) <= keys(b)`). `to_dict()` also returns deep copies, so mutating a
  serialized result cannot touch stored state either.

- `payload`: an inert JSON object. The graph reserves `_promotion`.
  Writes reject values outside the plain JSON types and nesting deeper than
  64 levels. The certificate binds the canonical statement and typed claim.
  The subject label and other user payload fields are unverified metadata.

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

  Edge hashes and `upstream_closure` follow explicit proof edges. The query
  closure also follows references stored in promotions.

## 4. Graph invariants (`EvidenceGraph`, `n0sys/graph.py`)

- **Append-only.** No update/delete methods exist; records are frozen
  dataclasses, and all caller-owned data (payloads, assumption predicates,
  proof witnesses) is deep-copied at ingestion so stored records never alias
  caller data. Accessors, serialized records and verifier callbacks also
  receive detached copies.

  Retractions and conflicts append new `refutation` nodes and
  `retracts`/`refutes` edges.

  Any tampering with stored fields is detected: `verify_node` / `verify_edge`
  re-derive content addresses and raise
  `GraphInvariantError("integrity_violation")`.

  `verify_integrity()` re-derives every ID and replays each edge hash in seq
  order, re-checks seq contiguity, proof-DAG acyclicity, assumption guards and
  promotion annotations, and returns `{"ok": bool, "violation_count": int,
  "violations": [...]}`.

- **Acyclic proof dependencies.** `depends_on`/`supports` edges (including
  self-loops) must keep the proof-dependency DAG acyclic; violations raise
  `GraphInvariantError("proof_cycle")`. `transfers_to` edges are non-proof
  hypothesis edges: cycles are recordable but they are never traversed as
  proof and never promoted.

- **Assumption-compatibility guard (write-time).** A `supports` edge requires
  `assumptions(src)` subset-of `assumptions(dst)`; a `depends_on` edge
  requires `assumptions(dst)` subset-of `assumptions(src)`. Violations raise
  `GraphInvariantError("incompatible_assumptions")`. The dependent endpoint
  must also carry all predicates in `assumptions_required`.

  `transfers_to`/`refutes`/`retracts` are recorded without this guard; the
  adjudicator fails closed on them at query time.

- **Fail-closed promotion (write-time).** `add_node(kind=
  "proven_under_assumptions", ...)` requires a `proof` witness, otherwise
  raises `GraphInvariantError("unsupported_promotion")`:

- A support proof has shape `{"kind":"support_edges","edge_ids":[...]}`. The
    list must contain distinct existing support edges. Each edge must target
    an original claim with the same subject, statement, domain and typed
    conclusion. The promotion must retain the assumptions of both endpoints
    and the edge.

    Query-time verification requires independently verified premises and
    identity of the certified conclusions.

- An exact proof has shape
    `{"kind":"exact_certificate","certificate":{...},"verifier":"verge_adapter_reference","claim_node_id":id,"claim":{...}}`.
    The original claim and promotion carry the same
    `payload.structured_claim`. It has `family`, `domain_tag` and
    `alpha_star`, with the last field a reduced rational with positive
    denominator. The proof repeats that binding.

    The display is `The sharp threshold of the FAMILY pencil is alpha_star =
    NUM/DEN`. The reference verifier pins family matrices, domain and
    normalization.

  - The graph owns the `_promotion` annotation. It stores the proof and its
    original claim references and forms part of the content address.

  - The benchmark harness has a separate allowlist of synthetic witnesses.
    Graph insertion and runner tasks cannot grant that authority.

## 5. Query-time adjudication (`n0sys/adjudicate.py`)

Queries first validate the entire graph and its insertion history. They use
a stable snapshot. Invalid stored records or a concurrent change during the
query raise `GraphInvariantError("integrity_violation")`.

- `dependency_closure(graph, node_id)` includes upstream support and dependency
  edges, original claim references and the support sources of promotions.
  Its hash covers the sorted closure node IDs.

- Adjudication evaluates each effective premise once in dependency order.
  An original claim reference can be unpromoted. Its failed proof premises,
  incompatible domain and conflicts still affect the promotion.

- A conflict edge applies when both endpoints share the query domain and the
  query assumptions cover the endpoints and the edge requirements. An attack
  from an active source refutes a claim anywhere in the closure. An active
  attack defeats its target and each source whose proof closure includes it.

  A source with all attackers defeated becomes active. Ungrounded cycles or
  only contested attacks yield unresolved conflict.

  A refutation addresses every record with the same subject, statement,
  domain, canonical assumptions and structured claim. A retraction addresses
  the named record ID.

  Conflict self-loops are rejected. Witnesses include each relevant
  counteredge once, ordered by sequence. The result records inapplicable attacks
  in `reasons` and exposes read-only witnesses. Serialization produces fresh dicts.

- A transfer first requires matching domains and every source assumption in the
  destination. If proposals exist for the pair, at least one must apply under
  the destination's assumptions. Both endpoints must verify in their own contexts.

  The transfer also resolves conflicts in the union of both proof closures under
  the destination's domain and assumptions. An active attack in the union or a
  refuted endpoint gives `refuted`. Otherwise, applicable contested attacks give
  `abstain_unresolved_conflict`.

  The result names the destination and reports the union's applicable attacks
  and counters. Provenance is ordered by sequence.
  The hash commits to the sorted node and edge IDs in the union.

- For an exact proof, the reference backend verifies the arithmetic, registered
  context and binding. A supplied callback also needs to approve. The system
  binds the signature before one invocation with the certificate and node
  context, or with the certificate alone for a one-argument callback.
  The callback's `incompatible_assumptions` status maps to
  `rejected_incompatible_assumptions`.

- `AdjudicationResult` wire dict (`to_dict()`, and dict-style access
  `result["status"]`, `result.get(...)`, `result.keys()`) has EXACTLY six
  fields

  - `status` and `verdict`
  - `provenance_chain` and `conflict_witnesses`
  - `dependency_closure_hash` and `query_node_id`

  A verified status maps to a supported verdict. Refutation and rejection
  statuses map to rejected. Abstention statuses map to abstain.

  A diagnostic `reasons` tuple is available as an attribute and via
  `to_full_dict()`.

## 6. Statuses

`verified | refuted | rejected_incompatible_assumptions |
rejected_unsupported_promotion | abstain_incomplete_closure |
abstain_unresolved_conflict`. An incomplete proof yields abstention or rejection.

## 7. Hygiene

Pure stdlib; zero floating-point literals/calls, zero complex, zero assert
statements, zero true-division operator, zero home paths, zero internal
tracking IDs or vendor names in these files; run with
`PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` so no bytecode caches are
written.
