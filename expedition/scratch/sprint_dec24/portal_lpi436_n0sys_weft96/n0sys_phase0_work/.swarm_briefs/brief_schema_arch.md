# Role: `schema-arch` — Evidence Graph Schema & Query-Time Adjudicator (`n0sys-phase0-swarm`)

You own:
- `n0sys/__init__.py`
- `n0sys/schema.py`
- `n0sys/graph.py`
- `n0sys/adjudicate.py`
- `docs/PHASE0_SCHEMA.md`

Read `README.md`, `docs/ISSUE1_EXCERPT.md`, and `docs/SOP27_CONSTRAINTS.md` first, and check the board for `@lead`'s shared interface contract.

## Exact Requirements
1. **Versioned Append-Only Content-Addressed Evidence Graph (`n0sys/schema.py`, `n0sys/graph.py`):**
   - `SCHEMA_VERSION = "0.1.0"`.
   - Canonical deterministic JSON serialization (`sort_keys=True`, `separators=(",", ":")`) computing immutable SHA-256 content-addressed IDs for every `ClaimNode` and `EvidenceEdge`.
   - `ClaimNode` fields: `node_id` (derived SHA-256), `kind` (`claimed | proven_under_assumptions | numerical_observation | refutation`), `source_rev`, `locator`, `subject`, `statement`, `assumptions` (sorted canonical tuple/list of structured assumption predicates), `domain_tag`, `payload` (pure JSON data; NEVER executable code), `seq` (append-only monotonic integer).
   - `EvidenceEdge` fields: `edge_id` (derived SHA-256), `edge_kind` (`supports | refutes | retracts | depends_on | transfers_to`), `src_id`, `dst_id`, `source_rev`, `locator`, `scope`, `assumptions_required`, `dependency_closure_hash` (SHA-256 of the sorted transitive upstream dependency subgraph of `src_id` at insertion time — encoding global context!), `seq`.
   - **Strict append-only invariant:** Existing nodes and edges are NEVER mutated or deleted. Retractions and conflicts append new `refutation` nodes and `retracts`/`refutes` edges preserving full conflict history.
   - **Acyclic proof-dependency invariant:** Typed proof-dependency edges (`depends_on`, `supports`) MUST be acyclic; attempting to insert a cycle raises a structured `GraphInvariantError`. (Broader `transfers_to` hypothesis edges may record cycles only when explicitly non-proof, never promoted.)
   - **Fail-closed promotion & assumption-compatibility guard:**
     - A `claimed` or `numerical_observation` node CANNOT be promoted to `proven_under_assumptions` without a verified supporting proof edge or independently checked exact certificate.
     - An inference/promotion edge from `src` (with assumptions `A_src`) to `dst` (with assumptions `A_dst`) MUST FAIL CLOSED if `A_src` is NOT a subset of `A_dst` (blocks silent dropping of hypotheses — e.g., conditional proof silently promoted to unconditional!).
2. **Query-Time Adjudicator (`n0sys/adjudicate.py`):**
   - Read-only local query engine operating over the full transitive proof & retraction DAG (NOT just 1-hop neighborhoods!):
     - Computes full `dependency_closure(node_id)` and checks whether ANY node in the transitive closure has an active `retracts` or `refutes` edge (propagating withdrawal/refutation transitively!).
     - Decouples proof status from lexical/topical similarity: explicitly rejects `transfers_to` proposals when assumptions or domain predicates are incompatible even if surface vocabulary overlaps!
     - **Fail-closed abstention default:** Returns explicit `status` in `{"verified", "refuted", "rejected_incompatible_assumptions", "rejected_unsupported_promotion", "abstain_incomplete_closure", "abstain_unresolved_conflict"}` together with exact provenance chain, conflict witnesses, and `dependency_closure_hash`.
3. **Exact Hygiene:** Pure Python stdlib ONLY, ZERO floats/complex, ZERO bare `assert`, ZERO `/` true-division, ZERO home paths, ZERO internal IDs/model names, `PYTHONDONTWRITEBYTECODE=1`.
4. Post `[milestone]` on the board tagging `@lead`, `@verge-adapter`, and `@adversary-qa` when your modules pass self-checks, and respond promptly to every adversarial finding from `@adversary-qa`!
