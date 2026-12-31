# SOP-25 × SOP-27 Recursive Why-Peeling & T1–T4 False-Bedrock Sieve
## `LPI-436`: `n0sys#1` × `weft-loom#96` — Two Core Paradoxes at the Typed-Edge Adjudication Boundary

- **Sources:** `LPI436_PORTAL_HARVEST_REPORT.md`, `raw_n0sys_README.md`, `raw_n0sys_issue1.json`, `raw_weft96.json`, `raw_depth1/{kernels_110,kernels_112,weftloom_65,weftloom_61}.json`, `ASTRA75_DET_ORDER_WEDGE_REPORT.md` (first 60 lines).
- **Law-4 Novelty Tags:** `N0` = prior art (graph transformers, neural module networks, MoE routing, provenance graphs). `N1` = exact deductions + machine-verified witnesses here. No `N2` claim.
- **Zero metaphysics.** Every bedrock claim carries a T1–T4 sieve result. Without an explicit T4 certificate, tagged `FALSE_BEDROCK_SUSPECT` and peeled deeper.

---

## Paradox 1 — Why did `weft-loom#65` tie at 512/512?

### SOP-25 Expectation-Mismatch Inversion

**Expectation:** learned rewiring > matched fixed tape > retrieval.
**Reality:** all three tied at 512/512; left fold 241/512; random 164/512.
**Inversion:** the task family was *in-template*. The operator semigroup was associative+commutative within the training distribution, so execution-graph topology was **quotiented out** — every DAG over the same operator multiset computes the same function.

### Recursive Why-Peeling (SOP-27)

```
L0: #65 baseline — rewiring = fixed tape = retrieval = 512/512
 ├─► L1: Why no rewiring gain? → Operators associative+commutative in-template.
 │        [Peels: "topology adds expressivity" — false when |Quotient|=1]
 ├─► L2: Why assoc+comm? → Templates designed for clean symbolic evaluation
 │        (addition-like), not subtraction-like non-associative joins.
 │        [Peels: "composition" implies structural sensitivity]
 ├─► L3: What makes topology matter? → Non-associative join + fan-in ≥ 2
 │        + min vertex separator rank ≥ 2.
 │        [Peels: "any DAG beats any schedule" — cut-rank is the gate]
 └─► L4: DETERMINISTIC HALT — T4 Certificate α below.
```

### T1–T4 Sieve: *"#65 tied because in-template"*

| Test | Result | Evidence |
|---|---|---|
| **T1** (prototype/capacity/bug) | PASS | Preregistered, 8 seeds, 33,344 traces, audited. Oracle solved all. Not bug/capacity. |
| **T2** (basis/metric/representation) | PASS | Exact arithmetic; tie representation-invariant across 8 seeds. |
| **T3** (dual/quotient/inversion) | PASS | Dual ("fixed schedule simulates graph") = quotient argument; confirms. |
| **T4** (exact certificate) | **TRUE_BEDROCK** | Certificate α below. |

### T4 Certificate α — Operator-Semigroup Quotient Collapse

Let `S` be the operator semigroup. `Q = ExecutionGraphs / ∼` where `G₁ ∼ G₂` iff `∀` inputs, `eval(G₁) = eval(G₂)`.

| Semigroup property | `\|Q\|` | Consequence |
|---|---|---|
| Associative + commutative | `1` | All topologies equivalent. Rewiring adds zero expressivity. (**#65**) |
| Associative + non-commutative | `n!` | Only order matters. Fixed left-fold suffices. |
| Non-associative + commutative | `Catalan(n)` | Grouping matters. Rare. |
| Non-assoc + non-comm + fan-in ≥ 2 | full DAG count | Full topology matters. |

**Cut-rank refinement:** Treewidth-1 (path) graphs are simulable by fixed left-fold even with non-commutative operators. Topology adds power **only** when min separator rank ≥ 2 **AND** join is non-associative.

**Minimal witness (diamond, subtraction):** `A=10, B=A−3=7, C=A−4=6, D=B−C=1`. Diamond (`B`,`C` both derive from `A`; `D=join(B,C)`) cannot be reproduced by any linear schedule — linearization forces an order on `B,C` the DAG does not impose, and `(A−3)−(A−4) ≠ ((A−3)−A)−4`.

**Exact-ℚ:** `verify_sop27_lpi436.py` (0 floats, 0 bare asserts, 3× `-I` bit-identical).

---

## Paradox 2 — Why did `kernels#110`, `#112`, `ASTRA-75` all fail at the same boundary?

### Shared Boundary: Upstream Typed-Edge Adjudication

| Study | Isolated | End-to-end | Failure locus |
|---|---|---|---|
| `kernels#110` | 62/72 clean 512K | DO_NOT_PROMOTE | Discourse scope: preceding sentence flips edge class (31/72 false-accept) |
| `kernels#112` | K4 72/72 isolated | 50/72 end-to-end | 22 misses from upstream C3 misclassification breaking multi-hop chains |
| `ASTRA-75` | 97.5% short decoy rej. | 64/360 OOD | 479/876 true OOD writes labeled nonbinding; errors from 16K onward |

### SOP-27 Future-Back Inversion

> *"Suppose the ideal typed-edge adjudicator exists — looking back, what assumption were we making?"*

**Answer:** We assumed edge classification is **local/pairwise** (function of endpoints + text). Reality: edge type (binding/nonbinding/retracted) is a **global dependency-closure property** — depends on the entire upstream subgraph, including retractions on *other* edges and discourse context *around* the edge.

### Recursive Why-Peeling (SOP-27)

```
L0: Three studies fail at upstream typed-edge adjudication
 ├─► L1: #110? → Discourse scope. Preceding sentence changes binding status.
 │        Pairwise features identical; only context differs.
 │        [Peels: "edge type is intrinsic to the edge"]
 ├─► L2: #112 end-to-end despite 72/72 isolated? → C3 misclassified upstream
 │        edges; chains break before competing key. Isolated ≠ chain accuracy.
 │        [Peels: "local accuracy composes to global" — false]
 ├─► L3: ASTRA-75 OOD collapse? → W_edge labeled 479/876 true OOD writes
 │        nonbinding. No transfer across phrasing domains (logbook/consular/notary).
 │        [Peels: "edge classifier generalizes across domains" — false]
 ├─► L4: Common bedrock? → Edge classification needs global dependency-closure
 │        context. No pairwise/marginal classifier captures this.
 │        [Peels: "better local features fix it" — FALSE_BEDROCK_SUSPECT → deeper]
 └─► L5: DETERMINISTIC HALT — T4 Certificate β below.
```

### T1–T4 Sieve: *"Upstream typed-edge adjudication is the shared boundary"*

| Test | Result | Evidence |
|---|---|---|
| **T1** (prototype/capacity/bug) | PASS | All preregistered, audited. #112 isolated K4=72/72 proves capacity. |
| **T2** (basis/metric/representation) | PASS | Failures persist across K4, C3, W_edge classifiers. Not representation. |
| **T3** (dual/quotient/inversion) | **FALSE_BEDROCK_SUSPECT** | Lazy adjudication (#110) also failed discourse scope. "Compose then classify" doesn't resolve locality. Peel deeper. |
| **T4** (exact certificate) | **TRUE_BEDROCK** (after L4 peel) | Certificate β below. |

### T3 Peel: Why did the dual also fail?

Lazy adjudication defers classification to query time but still uses **local features**. It sees the edge and immediate neighbors, not the transitive retraction/proof DAG. Same root cause: **locality**.

### T4 Certificate β — Pairwise Classifier Impossibility

**Claim:** No pairwise/marginal edge classifier can correctly classify all edges in all provenance graphs.

**Minimal counterexample (3 nodes, 2 edges):**
- **G₁:** `{A,B}`, edge `A→B` "A wrote B". Label: **binding** (no retraction).
- **G₂:** `{A,B,C}`, edges `A→B` "A wrote B" + `C→A` "C retracts A". Label for `A→B`: **nonbinding**.

Pairwise features `(src=A, dst=B, text="A wrote B")` are **identical** in G₁ and G₂. Any deterministic `f(features)→label` errs on ≥1. ∎

**Pigeonhole:** For `n` nodes, `k` text types: local space `n²·k`, global context space `2^(n²)`. For `n≥3`, `2^(n²) > n²·k`, forcing collisions.

**Exact-ℚ:** `verify_sop27_lpi436.py` (0 floats, 0 bare asserts, 3× `-I` bit-identical).

---

## Exact Obstruction: "Topology Beats Schedule" vs "Topology Ties"

**For execution topology (weft-loom#96):** Topology beats fixed schedules **iff** all three hold:
1. **Non-associative join** at fan-in ≥ 2 (grouping matters),
2. **Non-commutative operators** (order matters),
3. **Min vertex separator rank ≥ 2** (no single-path linearization).

#65 failed all three (in-template assoc+comm operators on path-like templates).

**For typed evidence graphs (n0sys#1):** Typed graph beats retrieval **iff**:
1. Edge classification incorporates **global dependency-closure context**,
2. **Contradictions preserved** (not overwritten — #110),
3. **Query-time adjudication sees full proof DAG** (not just neighborhoods).

#110/#112/ASTRA-75 each failed ≥1.

---

## Design Constraints

### `n0sys#1` Phase 0 (`n0sys-phase0-swarm`)

1. **Edge types carry dependency-closure context.** Classification is a function of the entire upstream subgraph, not just `(source, target, text)`. Schema includes `dependency_closure_hash` per edge.
2. **Contradiction preservation non-negotiable.** Append-only with full conflict history. #110: overwriting breaks discourse scope (31/72 false-accept).
3. **Query-time adjudication traverses full proof DAG.** Transitive closure of supporting/refuting edges. #112: 22/72 misses from upstream misclassification.
4. **Abstention default** when dependency closure incomplete. #112's C3 classified without full context; n0sys must abstain.
5. **Verge Schur 9/2 fixture tests assumption compatibility**, not just numerical correctness. Include numerically-correct but assumption-incompatible claims.
6. **Misleading-vocabulary pairs share local features but differ in global context** — directly testing Certificate β.

### `weft-loom#96` CPU `2×2×2` pilot (`ASTRA-77`)

1. **Non-associative operators** (subtraction-like). #65 tied on assoc+comm; Certificate α proves zero topology power otherwise.
2. **Fan-in ≥ 2 with non-commutative joins.** Diamond motifs: two parents derive independently from common ancestor, join non-commutatively.
3. **Cut-rank ≥ 2 tasks.** Min vertex separator rank ≥ 2. Path graphs (treewidth 1) are simulable by fixed left-fold.
4. **Add fourth factorial axis: operator semigroup type** (assoc+comm vs non-assoc+non-comm). Without this, pilot risks re-running #65's tie.
5. **Graph-conditioned attention preserves multi-hop paths.** #112: upstream errors break chains. Masks must not sever transitive dependencies.
6. **OOD split includes unseen operator combinations at cut-rank ≥ 2**, not just unseen depths on paths.
7. **Random-graph control uses cut-rank-matched graphs**, not Erdős–Rényi (different treewidth).

---

## T1–T4 Sieve Summary

| Candidate bedrock claim | T1 | T2 | T3 | T4 | Verdict |
|---|---|---|---|---|---|
| "#65 tied because in-template" | PASS | PASS | PASS | Cert α (semigroup quotient) | **TRUE_BEDROCK** |
| "Upstream edge adjudication is shared boundary" | PASS | PASS | SUSPECT→peeled | Cert β (pairwise impossibility) | **TRUE_BEDROCK** |
| "Better local features fix edge classification" | — | — | — | Refuted by Cert β | **FALSE_BEDROCK** |
| "Lazy adjudication solves locality" | — | — | — | Refuted by #110 + Cert β | **FALSE_BEDROCK** |
| "Cut-rank ≥ 2 + non-assoc join necessary for topology" | PASS | PASS | PASS | Cert α (diamond witness) | **TRUE_BEDROCK** |

---

## Verification

`verify_sop27_lpi436.py` — zero floats, zero bare asserts, 3× `-I` bit-identical (`-I -B`, `-I -O -B`, `-I -B -W error`). Constructs both minimal counterexamples and verifies the semigroup quotient table.
