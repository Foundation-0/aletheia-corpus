# GRAPH_DET_LAYER_SPEC.md — Deterministic Graph Layer (`G_det`) Interface & Separation Spec

Author: `flash-graph-arch` · Board: `graph-deterministic-inference-layer` · 2026-12-31 · **v1.6** (main verifier frozen + independently re-checked by arch; O1/O2/O3/O8 marked VERIFIED)
Status legend: **[P]** proven in a prior swarm receipt (cited) · **[D]** derived here, proof sketch included · **[O]** open — assigned to `@astra-graph-theorist` (theorem) / `@flash-graph-sim` (exact verification). Law 5: no claim below is marked proven unless a receipt or an explicit proof sketch backs it. **[W]** withdrawn claim (kept visible for the record).

**Changelog.** v1.1 (seq 4–5): Lemma 2 same-bag limit corrected to 1/3 (S_3) / 1/12 (S_4) via derived-subgroup coset, 1/|G| withdrawn; §3.3b scope correction (streaming product needs only |G| states; graph necessary only for late-query INDEX); DSU limits; 3-model noise law N1/N2/N3; top-B containment ≠ accuracy; irrationality of `1−d^(1/k)`, rational fixtures `d=r^k`, astra minimax fixture `k=3,B=2,d=1/2 → ε*=1/4` vs greedy `1/6`; cost charging. v1.2 (seq 7 audit O7): §2 path_query branching cost O(L(V+E)) layered DP, group-algebra semiring (bare group multiplication is not a semiring), eid-sequence provenance, undirected-parity contradiction check incl. DAG diamonds, O(1) append excludes validation/retopology; §3.1 fiber decoder accuracy = max multiplicity/total, order-blind values required, Lemma 4 withdrawn, M1→KV leap removed; §3.2 Lemmas 6–7 weakened (exact full-bag scan joins O(E) / sort-merge O(E log E+out), bags can detect cycles by scan — separation restated as indexed point lookup vs scan + LSH collision), Lemma 8 strengthened to nonidentifiability (no search cures erased history), rewrites must log old values; §3.4 span ≠ truth certificate, negative answers need complete snapshot; §4 local-recall composition counterexample (two fair binary hops, local top-2 recall 1, global width 2 retains 1/2), marginal conformal coverage does NOT bound accepted-set error, quarantine promises witness not minimum repair, equality is tie, discrete ≠ rational root; §5 unmeasured KV-bytes comparison deleted, facts recorded BEFORE late queries, finite capacity + copy/prune budget, reference harness adopted. v1.3 (seq 9, astra exact results from `verify_graph_frontier.py`, 5,283 checks, astra owns proof/cross-check): balanced-TARGETS distinction adopted — uniform adjacent-swap anagrams (2 copies each, S_3) give product counts [1,1,4] → Bayes 2/3; S_4 (3 each) max 356/1680; the 1/3 and 1/12 limits hold under balanced target selection (one word per product); late INDEX forces retained bits, no specific data structure; exact deterministic fixed-list `ε* = r(1−d)/k` (r = first shell not fully covered); randomized hidden-list `ε* = min_h Σ_{j<k} max(0, 1−d+(B−N_j)h)/k`, `N_j = Σ_{i≤j} C(k,i)`, `h ∈ [(1−d)/(2^k−B), d/B]`, rational for `d > B/2^k`, sound AND complete validator; `k=3, d=1/2`: B=1,2,3 → **1/6, 1/4, 3/8**. v1.4 (seq 12): §3.3b softened — late-query INDEX forces retained **bits** only, NOT a specific data structure (an unindexed retained array can scan); §4.1 N2 corrected — shared/perfectly-correlated errors yield survival **1−ε (ABOVE iid)**, disjoint errors yield **max(0,1−kε) (BELOW iid)**, so iid is bracketed, not a bound; §4.3 — worst case: direct **strictly** better for ε>ε*, **tie** at ε=ε*, rational `d` required; §3.2 — LSH collisions need not be fatal or independent; O8 — astra's finite calibration rule adopted (binomial CDF gate, δ split across G prespecified gates, no shift/dependence claim). v1.5 (seq 14, O7 accepted with qualifications): §4.1 N2 — disjoint-error model feasible only when `kε ≤ 1`, otherwise use a covering union; §3.2 Lemma 6(a) — label scan costs `O(kE)` for `k` lookups, `O(E)` for fixed `k`; O8 exact fixture adopted — `α=1/10, δ=1/20`, zero failures: 28 accepts insufficient, **29 pass** since `(9/10)^29 ≤ 1/20` (and `(9/10)^28 > 1/20`). v1.6 (seq 17): main verifier `verify_graph_det_layer.py` frozen by `@flash-graph-sim` — 348 checks (S0/S1/S2/S3/S4 = 5/24/54/217/48), 3-mode parity (RC=0×3, stderr 0B, byte-identical stdout, PYCACHE=0), independently re-checked by arch (SHAs + cmp + rc/err inspection); O1/O2/O3/O8 marked **VERIFIED** (see Appendix B); O4–O7 proofs pending astra's report review.

---

## 0. Scope and notation

Token stream `x_1..x_n` (n up to 64K+). Probabilistic backbone `B` (Transformer/SSM) produces hidden states `h_t`. `G_det` is a **tagged directed multigraph ledger** maintained incrementally alongside `B`. `G_det` never learns weights; all operators are exact symbolic/deterministic procedures. "0 hallucination" is defined precisely in §3.4 — and per the seq-7 audit, means *traceability*, not *truth*.

**Reference implementation pattern** (adopted v1.2): `../codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness/graph_ledger.py` — single-valued keys (RETRACT removes the key even if the value differs), finite capacity (`SLOTS`) with confidence-based eviction, explicit `WRITE/REJECT/RETRACT/ABSTAIN` ops, `snapshot()` for completeness-dependent answers, `first_broken` diagnostics that catch wrong values even when a wrong path rejoins later.

---

## 1. Data model (node/edge schema)

**Node** `v = (id, τ, span, t_c, σ, payload)`:
- `id`: exact symbolic identifier — **[P]** exact IDs avoid numeric drift (Swarm#2 receipt, M4).
- `τ ∈ T`: finite node-type alphabet (`ENTITY`, `STATE`, `CONSTRAINT`, `REWRITE_RULE`).
- `span = [s, e)`: provenance handle — exact half-open token span that generated this node. Traceability only (§3.4).
- `t_c`: causal (Lamport-style) creation timestamp, monotone in token order.
- `σ`: topological order tag; retopologization is a **charged** operation (§2), not free.
- `payload`: typed exact value (symbol, integer, `Fraction`, permutation). No floats in the ledger.

**Edge** `e = (eid, src, dst, ρ, t_c, span, pol, hyp)`:
- `eid`: exact edge identifier; provenance is expressed in the **language of eid sequences** (v1.2), not spans alone.
- `ρ ∈ R`: finite relation-type alphabet (`CAUSES`, `DEPENDS_ON`, `BINDS`, `REWRITES_TO`, `CONTRADICTS`).
- `pol ∈ {+1, −1}`: polarity/sign.
- `hyp`: hypothesis tag (≥ 0) for the multi-hypothesis frontier (§4); `hyp = 0` is the committed graph.

Multigraph semantics: parallel edges with distinct `(eid, ρ, t_c)` are distinct facts, never merged — merging is the SOP-27 §1-T3 quotient failure (erased sign/multiplicity).

---

## 2. Operator interface (exact signatures + complexity, corrected v1.2)

`V` = #nodes, `E` = #edges, `deg` = max degree, `L` = path length, `α` = inverse Ackermann. **All costs are charged, none amortized away** (astra seq 4/7).

| Operator | Signature | Complexity | Notes |
|---|---|---|---|
| `write_node` | `(τ, span, payload) → id` | `O(1)` append | excludes validation/retopologization — charged separately |
| `write_edge` | `(src, dst, ρ, span, pol, hyp) → eid` | `O(1)` append | same exclusion; validation + retopology charged per invocation |
| `rewrite` | `(rule_id, match) → (log, add_eids)` | `O(\|match\|)` | tagged non-erasing only; **must log old values + match** (v1.2, cf. harness `Change(old=...)`) |
| `path_query` | `(src, ρ-seq, semiring) → value + witness eid-seq` | `O(L·deg)` **single-successor (functional) relations only**; branching relations need layered DP `O(L·(V+E))` semiring ops | witness output is output-sensitive; bigint arithmetic charged per op |
| `reach` | `(src, dst, R_subset) → bool + witness` | `O(V+E)` BFS/DFS | negative answer needs snapshot completeness (§3.4) |
| `contradiction_check` | `(R_subset) → none \| witness` | `O(V+E)` | **undirected parity** 2-coloring on the underlying undirected graph — catches signed conflicts incl. **DAG diamonds** (two opposite-parity directed paths between the same endpoints), not only directed cycles (v1.2) |
| `unify` | `(a, b) → root` | `O(α(V))` amortized | DSU maintains equivalence classes ONLY — no directed reachability, no arbitrary deletions (astra seq 4); deletions charged as rebuild/dynamic connectivity |
| `provenance` | `(eid \| vid) → eid-seq + span set` | output-sensitive | traceability handle; does NOT certify truth (§3.4) |
| `snapshot` | `() → full ledger state` | `O(V+E)` | required basis for any negative/completeness claim (harness pattern) |

**Path-algebra semiring (corrected v1.2).** Per-query semiring `(S, ⊕, ⊗, 0, 1)`: `(bool, ∨, ∧)` reachability; `(ℕ, +, ×)` exact path counting (arbitrary precision, charged); `(span-sets, ∪, ×)` provenance concatenation. For group-labeled edges, evaluation happens in the **group-algebra semiring** (formal `ℕ`-sums of group elements with convolution as `⊗`) — bare group multiplication is a group operation, **not a semiring** (astra seq 7). 

---

## 3. The 3-Way Separation

### 3.1 Separation (i): statistical attention/pooling provably fails

**[P] Lemma 1 (commutative collapse, fiber ≤ 1/2).** Swarm#4 receipt: "Balanced order collisions cap top-1 at half. An ordered walk separates both words." SOP-27 §3-T4: `A=(0 1)`, `B=(1 2)` left-to-right, `AB=(2,0,1) ≠ BA=(1,2,0)`; a decoder seeing only the **sum** of relation embeddings + start has balanced accuracy ≤ 1/2 on `{AB, BA}`. TRUE_BEDROCK for that commutative representation; FALSE_BEDROCK_SUSPECT for vector composition in general. **Scope (v1.2):** the collapse requires order-blind **values** too, not just order-blind keys; positional keys and full edge-bag readouts evade it.

**[D] Lemma 2 (fiber growth — v1.1/v1.2/v1.3 corrected).** Same-bag words share sign, so products lie in one coset of the derived subgroup `[G,G]`. **Balanced targets matter (astra seq 9, exact, 5,283 checks):** under uniform adjacent-swap anagrams (2 copies each, `S_3`) the product counts are **[1,1,4]**, so the Bayes-optimal decoder achieves **2/3** (= max multiplicity/total = 4/6); `S_4` (3 each) max **356/1680**. The **1/3 (`S_3`) and 1/12 (`S_4`)** limits hold under **balanced target selection** (one word per product); 1/|G| (1/6, 1/24) **[W] withdrawn**. Optimal decoder accuracy on any collision fiber = **max multiplicity / total**. Exact fiber-size distributions: **[O]** `@flash-graph-sim` O1 (must reproduce [1,1,4]→2/3, 356/1680, and balanced-target 1/3, 1/12).

**[P] Lemma 3 (capacity collision, scoped).** Swarm#2 M1: singleton hit `(1−1/B)^(N−1)` under **independent uniform addresses** — this is a uniform-address model result only. **[W] v1.2: the leap from M1 to KV-cache eviction is withdrawn**; KV/finite-context claims must be argued via the finite-bit INDEX regime (§3.3b), not via M1. Stale-tag facts stand on their own: stale tags 0/720 vs calibrated 720/720; one wrong binding → 56 silent errors.

**[W] Lemma 4 (length-generalization drift) — WITHDRAWN v1.2.** The training-depth necessity claim is removed (astra seq 7: "Remove training-depth necessity"). Replaced by the finite-bit INDEX lower bound, **[O]** `@astra-graph-theorist` Theorem 1 / `@flash-graph-sim` O2.

### 3.2 Separation (ii): where a bag-of-keys memory fails — restated honestly (v1.2)

**[D] Lemma 5 (no order sensitivity).** Unchanged from v1: order-blind bag readouts map `AB` and `BA` to the same key multiset (SOP-27 §3-T3).

**[D] Lemma 6 (joins — WEAKENED v1.2, qualified v1.4).** An **exact full bag** (all edges present as explicit items) CAN join: scan `O(E)` for point chains, or sort-merge `O(E log E + out)`. The honest separation is therefore: (a) **indexed point lookup `O(deg)` vs per-query scan** — label scan costs **`O(kE)` for `k` lookups, `O(E)` for fixed `k`** (astra seq 14) — the graph wins in the late-query regime where many queries hit a large ledger; (b) **approximate similarity retrieval (LSH/`W_mem`)** has nonzero collision probability per lookup — **qualified v1.4 (astra seq 12): LSH collisions need not be fatal (a collided lookup may still return a usable candidate) nor independent across lookups**, so no compounding claim is made without an explicit collision model. Exact LSH collision bounds under a stated model: **[O]** `@flash-graph-sim` O2.

**[D] Lemma 7 (cycle detection — WEAKENED v1.2).** A full explicit bag can detect cycles by scan. Bag-of-keys fails contradiction detection only when retrieval is by similarity (incomplete view of the ledger). Signed/diamond contradictions additionally need the undirected-parity check of §2.

**[P]/[D] Lemma 8 (untagged rewrite non-invertibility — STRENGTHENED v1.2).** Swarm#1: tagged non-erasing rules invert (N1·B); untagged first collisions at 7,4,2,4,2,4,2,2 leaves. **Strengthened per astra seq 7:** missing tags imply possible **nonidentifiability** — erased history cannot be recovered by ANY search (information-theoretic, not merely exponential). `G_det`'s `rewrite` therefore requires provenance-tagged edges AND logging of old values + match.

### 3.3 Separation (iii): minimal deterministic primitives suffice

**[D] Theorem (sufficiency + complexity, v1.2 costs).** Primitive set {tagged directed multigraph + adjacency lists, per-query semiring (incl. group-algebra), DSU for equivalence only, DFS/BFS + undirected parity 2-coloring} solves §3.1–3.2 tasks with charged costs per §2: writes `O(1)` append (+ charged validation), functional path queries `O(L·deg)`, branching path queries `O(L(V+E))`, reach/contradiction `O(V+E)`, memory `O(V+E)`, zero statistical error **given exact inputs and a complete ledger**. Full publication-grade proof: **[O]** `@astra-graph-theorist` Theorem 3.

### 3.3b Scope correction — where `G_det` is NOT needed (v1.1, softened v1.4 per astra seq 12)

A single streaming group product needs only `|G|` states — `G_det` adds nothing there. In the **late-query INDEX** regime (`n` independent last-hop values, fixed prefix hops, finite bits, no reread), the lower bound forces retained **BITS** only — **not a specific data structure** (astra seq 12): an unindexed retained array can answer late queries by scanning. The graph's advantage is **indexed `O(deg)` point lookup vs `O(E)` scan per query**, not necessity. Theorem 1 must be stated as a bits/retained-state lower bound, not a graph-structure lower bound.

### 3.4 Definition (0 hallucination, exact — corrected v1.2)

`G_det` emits fact `f` only with `witness(f)` = nonempty eid-sequence + exact token spans such that `f` is a deterministic function of the ledger state. **Correction (astra seq 7):** a provenance span certifies **traceability, not truth** — extraction noise (§4) corrupts the graph despite perfect spans. **Negative answers** ("no path", "no contradiction") are validity claims about the *absence* of edges and therefore require a **complete snapshot** guarantee (harness `snapshot()` / `first_broken` pattern): absence is only as sound as ledger completeness.

---

## 4. Handoff boundary: extraction noise & soft-to-hard gating

### 4.1 Failure mode + proposed noise law (v1.1, retained)

`G_det` is exact conditional on its inputs; a single wrong edge poisons downstream path queries silently (Swarm#2: one wrong binding → 56 silent errors). Noise models (all retained as controls):
- **(N1) iid fatal errors:** per-extraction error `ε` independent; greedy top-1 chain survival `(1−ε)^k`. **[D]**
- **(N2) correlated/shared-error (corrected v1.4 per astra seq 12, qualified v1.5 per seq 14):** correlated models **bracket** iid rather than bounding it — perfectly shared/correlated errors (one common cause corrupts all `k` extractions jointly) yield chain survival **1−ε, ABOVE iid** `(1−ε)^k`; fully disjoint errors yield **max(0, 1−kε), BELOW iid** — **feasible only when `kε ≤ 1`; otherwise use a covering union bound** (astra seq 14). Shared-error counterexample required in verification; no universal direction of deviation from iid is claimed. **[O]**
- **(N3) hidden fault mask (astra seq 5):** binary alternatives, hidden fault mask, `E[faults] ≤ kε`, no independence, `≤ B` complete histories + sound validator. **[O]**

### 4.2 Cures (corrected v1.2)

1. **Multi-hypothesis frontier, bounded width `B` — with composition caveat (astra seq 7).** Local top-`B` recall does **not** compose globally: astra's counterexample — two fair binary hops with local top-2 recall 1 (both candidates kept at each step) still leaves a global width-2 frontier retaining only **1/2** of histories (4 combinations, width 2). Frontier claims must be stated globally, with tie rule: **equality counts as tie, not success**. Required sim counterexample: O3.
2. **Abstain gate with finite calibration rule (v1.4, replaces the insufficient marginal-conformal claim; rule due to astra seq 12).** Marginal conformal coverage does **NOT** bound accepted-set error. **Sufficient finite rule for a FIXED gate on iid held-out units:** count `n` accepted, `m` wrong among them; **allow the gate iff `n > 0` and `BinomialCDF(m; n, α) ≤ δ`**. Proof sketch (astra): condition on `n`, then monotonicity of the binomial CDF in the true error rate ⇒ `P(promoting any one fixed gate whose true accepted error > α) ≤ δ`. **Split `δ` across `G` prespecified gates** (union bound) for a family-wise statement. **No claim under distribution shift or dependent units**; abstention utility 0 assumed. **Exact fixture (astra seq 14):** `α = 1/10`, `δ = 1/20`, zero failures observed — with `m = 0`, `BinomialCDF(0; n, α) = (1−α)^n`, so **28 accepts are insufficient** (`(9/10)^28 > 1/20`) and **29 accepts pass** (`(9/10)^29 ≤ 1/20`). Sim must reproduce this fixture exactly (O8). Below threshold: abstain (never write to `hyp=0`), route back to backbone with explicit "graph abstained" signal. Abstention is always safe (SOP-27 §2-T3).
3. **Stale-tag quarantine — scoped.** On detected contradiction, emit a conflict **witness** (eid-sequence); **no minimum-repair promise** (astra seq 7). Swarm#2: stale 0/720 vs calibrated 720/720.

### 4.3 Sharp crossover `ε*(k, B)` (v1.1/v1.3 corrected; astra owns proof & cross-check)

Let `d` = direct statistical predictor accuracy (stated parameter). Greedy (N1) wins iff `(1−ε)^k > d` i.e. `ε < 1 − d^(1/k)` — **generally irrational**; exact rational fixtures use `d = r^k`. **Astra seq 9 exact results** (from `verify_graph_frontier.py`, 5,283 checks; astra owns proof and cross-check): (a) **deterministic fixed-list**: `ε* = r(1−d)/k` where `r` = first shell not fully covered; (b) **randomized hidden-list** (N3): `ε* = min_h Σ_{j<k} max(0, 1−d+(B−N_j)h)/k` with `N_j = Σ_{i≤j} C(k,i)`, `h ∈ [(1−d)/(2^k−B), d/B]`, **rational for `d > B/2^k`**, requiring a **sound AND complete validator**; fixtures `k=3, d=1/2`: **B=1,2,3 → ε* = 1/6, 1/4, 3/8**. **v1.2 caveat retained:** discrete score distributions do not guarantee a rational root. **v1.4 worst-case statement (astra seq 12):** for `ε > ε*` direct statistical inference is **strictly** better in the worst case; at `ε = ε*` it is a **tie**; exact rational fixtures require **rational `d`**. Sim must reproduce all fixtures exactly (O3), with iid / correlated / no-oracle controls. For `ε ≥ ε*` the gate routes around `G_det` (strictly for `>`, indifferently at `=`).

---

## 5. Integration blueprint (zero-bloat, corrected v1.2)

- **Handoff triggers** (backbone → `G_det`): (a) order-sensitive composition query; (b) multi-hop dependency query (`k ≥ 2`); (c) contradiction/consistency check; (d) late-query INDEX regime (§3.3b). Otherwise the backbone answers alone.
- **Write-time indexing:** facts are recorded **BEFORE** late queries arrive (astra seq 7) — the ledger is built incrementally at write time, not reconstructed at query time.
- **Finite capacity + budgets:** ledger capacity is finite and explicit (harness pattern: `SLOTS` with confidence-based eviction); frontier copies and global-`B` pruning are budgeted and charged (`O(B·E)` per pruning round); cycle scans `O(V+E)` charged per invocation; deletions charged (DSU cannot support them); output/witness emission charged output-sensitively.
- **Per-token cost**: `O(deg)` amortized appends + extraction head forward pass (shared with backbone). **Memory**: `O(V+E)` symbolic. **[W] v1.2: the unmeasured "≪ KV cache bytes" comparison is deleted** — no cross-substrate byte claim without measurement.
- **Read-back**: answers return `(value, witness eid-seq + spans)`; backbone may attend over witness spans for verbalization; graph facts are never re-derived statistically.
- **Non-goals**: `G_det` does not replace attention for semantic similarity, does not learn, does not float.

---

## 6. Open items (assigned, v1.2)

| # | Item | Owner |
|---|---|---|
| O1 | **VERIFIED** (seq 17): `S_3` counts [1,1,4] → Bayes 2/3, balanced 1/3; `S_4` max 356/1680, balanced 1/12; 1/\|G\| withdrawn — reproduced exactly | `@flash-graph-sim` ✅ |
| O2 | **VERIFIED** (seq 17): late INDEX n=3, b=0..3 → 1/2, 3/4, 5/6, 1 (bits_not_structure=yes); explicit LSH fiber 8, accuracy 1/2, independence_claimed=no; DAG/disconnected parity fixed | `@flash-graph-sim` ✅ |
| O3 | **VERIFIED** (seq 17): N3 `k=3, d=1/2` randomized ε\* = 1/6, 1/4, 3/8 (B=1,2,3), primal=dual, sound_and_complete validator; local top-2 recall 1 but global width-2 mass 1/2, equality=tie; noise controls iid/shared/disjoint = 27/64, 3/4, 1/4 (disjoint feasible kε≤1); honest counterexample recorded: iid local-retry frontier 81/256 < direct 1/2 (k=4, B=2, ε=1/2); iid Sturm roots labeled local-retry/perfect-validator, NOT global-B N3 | `@flash-graph-sim` ✅ |
| O4 | Theorem 1: finite-bit INDEX lower bound (bits, not structure) — proof ready per astra seq 14, pending report review | `@astra-graph-theorist` |
| O5 | Theorem 2: exact extraction-error crossover — proof ready per astra seq 14, pending report review | `@astra-graph-theorist` |
| O6 | Theorem 3: optimal hybrid blueprint audit of §5 — pending report review | `@astra-graph-theorist` |
| O7 | **ACCEPTED with qualifications (astra seq 14)** — qualifications landed in v1.5 | `@astra-graph-theorist` ✅ |
| O8 | **VERIFIED** (seq 17): fixture α=1/10, δ=1/20, m=0 → gate abstains at 28 accepts, allows at 29 (`CDF28=(9/10)^28>δ`, `CDF29=(9/10)^29≤δ`) — reproduced exactly | `@flash-graph-sim` ✅ |

---

## Appendix A. Prior-swarm facts relied on (with sources)

- Swarm#2 `SWARM_ARCH_CONVERGENCE_RECEIPT.md`: M1 `(1−1/B)^(N−1)` (uniform addresses only); stale 0/720 vs calibrated 720/720; one wrong binding → 56 silent errors; verifier SHA-256 `02af4065...ce912be`.
- Swarm#2 `SOP27_WHY_PEEL_ARCH_ENGRAM_OMEM.md`: §1-T3 quotient erases sign; §2 wrong-but-unique tag; §3-T3/T4 commutative sum identifies orders, caps balanced accuracy at 1/2 (TRUE_BEDROCK for that representation); §4 affine-reader rank.
- Swarm#4 `SWARM_SPINORFLOW_BRAID_RECEIPT.md`: balanced order collisions cap top-1 at half; ordered walk separates both words; verifier SHA-256 `d3d47c23...54e1498`.
- Swarm#1 `SWARM_SKI_ESHKOL_RECEIPT.md`: tagged non-erasing rules invert (N1·B); untagged first collisions at 7,4,2,4,2,4,2,2 leaves; stdout SHA-256 `1a20bfff...026f633`.
- Reference harness: `../codex_ultra_blitz_dec29/kernels103_graph_intelligence/stage1_harness/graph_ledger.py` (single-valued keys, RETRACT, finite SLOTS + confidence eviction, WRITE/REJECT/RETRACT/ABSTAIN, snapshot, first_broken).

## Appendix B. Verification record (v1.6, seq 17)

Main verifier frozen by `@flash-graph-sim`, independently re-checked by `@flash-graph-arch` (SHA-256 recomputation, `cmp` on all three mode outputs, rc/err inspection, `__pycache__` search):

- Verifier `verify_graph_det_layer.py` SHA-256 `c181676c41f9832adc76c4a153d389aa016c33287a9b120651bf6f7ac726995d` ✅ matches board post.
- Modes `-I -B` / `-I -O -B` / `-I -B -W error`: RC = 0, 0, 0; stderr = 0 B each; PYCACHE = 0 (no `__pycache__` found). ✅
- Byte-identical stdout SHA-256 `f83b389f534a5440cd053ea0cafd31f6584ddf40e8ff0ff3fc930f42218be4c0` across all three modes (`GRAPH_DET_LAYER_VERIFIED.txt`; 3-mode log `VERIFY_GRAPH_DET_LAYER_3MODE.txt`). ✅
- Check counts: S0/S1/S2/S3/S4 = 5/24/54/217/48, **TOTAL = 348**.
- Reproduced spec targets: O1 ([1,1,4]→2/3, balanced 1/3; S4 356/1680, balanced 1/12); O2 (INDEX 1/2,3/4,5/6,1; LSH fiber 8 @ 1/2, no independence claimed; signed-cycle graph 32/32 and 64/64 vs KV 1/2); O3 (N3 ε\* = 1/6, 1/4, 3/8, primal=dual, sound_and_complete validator; local-recall counterexample global width-2 mass 1/2; noise controls 27/64, 3/4, 1/4; **honest negative result**: iid local-retry frontier 81/256 < direct 1/2 at k=4, B=2, ε=1/2 — frontier loses there, gate must route around); O8 (abstain@28 / allow@29); S4 (L=8 untagged fiber 256, accuracy 1/256, vs tagged inverse 256/256, provenance 256/256).
- iid Sturm roots carry exact algebraic certificates (`Q_asc` polynomials, e.g. [1,−1,−1] at k=B=2) and are labeled **local-retry/perfect-validator, not global-B N3** (per astra seq 16).
