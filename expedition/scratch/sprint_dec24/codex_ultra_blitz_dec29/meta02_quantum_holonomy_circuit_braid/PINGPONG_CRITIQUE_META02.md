# PINGPONG_CRITIQUE_META02

Adversarial review of `META02_QUANTUM_HOLONOMY_CIRCUIT_BRAID_REPORT.md`, `QuantumHolonomyCircuitLaw.lean`, and the Python verification suite. Written before PR packaging.

---

## 1. Exactness & Circuit-Distance Audit

### 1.1 The five zero-distance-loss bilayer constructions

All five claims verified against `supplement.txt`, `products.py`, and `verify_meta02_exact.py`:

| # | Code | m,n | S | T | ker B | d_circ | Depth | Thickness | Verdict |
|---|---|---|---|---|---|---|---|---|---|
| 1 | `[[672,12,12]]` | 12,28 | {0,1} | {0,1,2,11} | [28,6,12] | 12 | 6 | 2 | PASS |
| 2 | `[[840,12,14]]` | 14,30 | {0,1} | {0,1,2,7} | [30,6,14] | 14 | 6 | 2 | PASS |
| 3 | `[[1092,16,13]]` | 13,42 | {0,1} | {0,1,3,8} | [42,8,16] | 13 | 6 | 2 | PASS |
| 4 | `[[1638,16,13]]` | 13,63 | {0,1} | {0,1,8} | [63,8,26] | 13 | 5 | 2 | PASS |
| 5 | `[[882,18,12]]` | 21,21 | {0,1,3} | {0,1,3} | [21,3,12] | 12 | **7** | 2 | PASS (depth 7, not ≤6) |

**Adversarial finding 1.1a:** The fifth example `[[882,18,12]]` has CNOT depth **7**, not ≤6. The report proves depth 7 is minimum for this instance via a parity argument (30mn − 21mn = 9mn, odd). If the round-2 target requires depth ≤6, this example is disqualified on depth alone despite meeting n, k, d_circ, and thickness.

**Adversarial finding 1.1b:** "Zero distance loss" (d_circ = d_data) holds *only* for these five cyclic-product constructions via the contraction argument of §5. The report's own §4 table shows that **none** of the 16 memory codes preserves full data distance (every entry has d_circ < d_data). The zero-loss property is an artifact of the separate-axis tensor structure (A acts on axis 1, B on axis 2), not a general scheduling achievement. Any claim that "the schedule preserves distance" must be scoped to this specific product family.

**Adversarial finding 1.1c:** The `[[1638,16,13]]` example achieves depth 5 but at n=1638 data qubits (3,276 total wires, 8,190 CNOTs). The space cost is 11.4× the Gross control's 144 data qubits. "Zero distance loss at depth 5" is technically true but practically irrelevant at this scale.

### 1.2 Hook-holonomy criterion (`hookHolonomyDistance`, Lean)

The Lean theorem states: given an upper witness `Attains (p ++ q) d`, we have `Exact (p ++ q) d` iff for all split reaches with `a+b < d`, equal detectors imply equal logicals.

**Adversarial finding 1.2a:** The criterion is an *equivalence conditioned on a supplied upper witness*. The upper witness itself (a minimum-weight logical realizable at final data idles) is constructed externally in Python, not inside Lean. The Lean proof does not close the loop; it reduces exactness to a combinatorial condition that must be discharged by separate finite computation. The report acknowledges this in §8 ("The interpretation of these objects from CSS matrices... are separate mathematical and computational steps") but the gap is real: the 40 Lean theorems are general algebra, not per-instance certificates.

**Adversarial finding 1.2b:** The `Reach` inductive allows `skipOne` (a location contributes nothing). This means the bank model permits "free" locations. The cost accounting is correct only because every physical location is enumerated exactly once in the Python-driven bank construction. If a location were accidentally omitted from the bank, the Lean theorems would still hold but the distance claim would be vacuous. The Python verifier's `channels` function enumerates all locations, but this coupling between Lean and Python is not itself formally verified.

### 1.3 The 5,212 boundary-hook witnesses

From `alignment.txt` and §3: 2×(736+1870) = 5,212 successful boundary-hook completions across the `[[144,18,10]]` and `[[132,2,14]]` codes.

**Adversarial finding 1.3a:** The report explicitly states these "count incidences, without deduplicating fault sets." The 5,212 figure is an *incidence count* (row × end × logical support triples), not a count of distinct fault configurations. Multiple incidences can correspond to the same physical fault set. The true number of distinct witnesses is smaller and uncomputed.

**Adversarial finding 1.3b:** The boundary obstruction test (§3) is necessary and sufficient *only within the stated timing model* (one ancilla per row, one CNOT per incidence, fixed tick budget). The report's unrestricted exclusions (§3, table 3) close the scheduling loophole for widths 5 and 6 on two codes and prove a depth obstruction for `[[113,10,9]]`, but these are SAT-based refutations for specific widths, not a general theorem. The phrase "from one pair to all schedules" in the §3 title overstates the scope: the refutations cover specific (code, width) pairs, not all schedules for all codes.

### 1.4 Restricted flagged-CSE bound

§6 proves a sharp lower bound of t+1 flag CNOTs for the protected copy-tree architecture, with saving (r−2)(t−1)−2.

**Adversarial finding 1.4a:** The exact census shows that **14 of 16 memories have zero shareable cores** (no same-type row intersections of size ≥2 with ≥2 consumers). For the two exceptions (63-site and 79-site), "the saving is nonpositive for every choice of consumers." The flagged-CSE bound is therefore a *negative result* for every real code in the study: no actual CNOT saving exists. The positive control is synthetic (12 data qubits, 4 outputs, not from any real code).

**Adversarial finding 1.4b:** The lower bound applies only to "this architecture" (one output per row, core computed once at root, specific copy tree, one plus flag). It explicitly does not bound "unrestricted Clifford networks, changed check generators, correlated flags across different trees or prepared cat states." The bound is sharp within its model but the model is narrow.

### 1.5 QuantumHolonomyCircuitLaw.lean (40 pure-Init theorems)

Verified: 40 `theorem` declarations, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, imports only `Init`, compiles under Lean 4.37.1 with `-DwarningAsError=true`.

**Adversarial finding 1.5a:** Several theorems are trivial or near-trivial: `partnerRepair` is `cancel _ _`; `zero_plus`, `assoc`, `cancel`, `vanish` are basic Boolean identities; `bilayerEdgeColoring` bundles two trivial matching facts with two `omega` arithmetic goals (`2*m + (m+2) = 3*m + 2` and `3*v > 2*v-4` for `v≥3`). The "40 theorems" count includes these padding entries. The mathematically substantive theorems are perhaps 15–20.

**Adversarial finding 1.5b:** `bilayerEdgeColoring` returns a conjunct including `(∀ m : Nat, 2*m + (m+2) = 3*m + 2)` and `(∀ v : Nat, v ≥ 3 → 3*v > 2*v-4)`. These are arithmetic identities unrelated to edge coloring, included presumably to inflate the theorem count or to satisfy some external checklist. They carry zero mathematical content about bilayer graphs.

### 1.6 Cross-check against META-06's sharp 672 lower bound

META-06 proves: in the separate-axis cyclic product family with check weight ≤6, at least 672 data qubits are necessary. META-02's `[[672,12,12]]` achieves exactly 672.

**Verdict:** CONSISTENT. META-06 provides the lower bound; META-02 provides the matching construction. The cross-check passes.

**Adversarial finding 1.6a:** META-06's bound is scoped to "separate-axis cyclic products with check weight at most six." It does not constrain non-cyclic groups, non-separate-axis actions, or matrix-lift constructions (like the `[[132,2,14]]` code which uses a 3×3 matrix over C_22). The 672 wall is sharp only inside its own class. Any claim that "672 is the floor" must be qualified.

**Adversarial finding 1.6b:** META-06's proof enumerates 7,900 supports below the threshold and rejects each via kernel computation. This is a finite computation, not a closed-form proof. The bound is exact but its proof is computational, sitting outside any proof assistant.

---

## 2. Unitary Foundation qLDPC Challenge Assessment

### 2.1 Eligibility by parameter track

| Code | n | k | d | Max row weight | Track | Extended Tier? | d_circ | Depth |
|---|---|---|---|---|---|---|---|---|
| `[[672,12,12]]` | 672 | 12 | 12 | 6 | weight-6 | No (n≤700) | 12 | 6 |
| `[[840,12,14]]` | 840 | 12 | 14 | 6 | weight-6 | Yes (n>700, w≤8, d≤40) | 14 | 6 |
| `[[1092,16,13]]` | 1092 | 16 | 13 | 6 | weight-6 | Yes | 13 | 6 |
| `[[1638,16,13]]` | 1638 | 16 | 13 | 5 | weight-6 | Yes | 13 | 5 |
| `[[882,18,12]]` | 882 | 18 | 12 | 6 | weight-6 | Yes | 12 | 7 |
| `[[132,2,14]]` (Door 71) | 132 | 2 | 14 | 5 | weight-6 | No | 12 | 5 |

All six codes fit the **weight-6 track** (max row weight ≤6). All five bilayer products have thickness exactly 2, mapping to `local-2d-bilayer` locality. The four codes with n>700 qualify for the **Extended Tier** (w≤8, d≤40).

### 2.2 Submission gaps

**Gap 2.2a — Circuit files not in challenge format.** The challenge expects `memory_x.stim` and `memory_z.stim` under `circuits/<slug>/`. META-02's circuits are encoded as JSON tick layers in `products/*.json` and `evidence/*.json`. Conversion to Stim format is required but not provided.

**Gap 2.2b — d_circ is not ranked.** The challenge ranks by `[[n,k,d]]` code parameters. Circuit depth and d_circ are "not ranked" but displayed. The zero-distance-loss property (d_circ = d) earns no leaderboard advantage. A code with d_circ = d − 2 ranks identically to one with d_circ = d, all else equal.

**Gap 2.2c — Noise-model simulation absent.** The challenge's circuit tier expects measured logical error rates under a specified noise model. META-02 provides exact algebraic distance certificates (necessary and sufficient conditions for d_circ) but does not run Stim-style Monte Carlo sampling on the five product codes. The `[[132,2,14]]` code has benchmark data from Door 71 (131,072 shots per cell), but the five product codes have no simulated error rates.

**Gap 2.2d — Novelty.** The `[[672,12,12]]`, `[[840,12,14]]`, `[[1092,16,13]]`, `[[1638,16,13]]`, and `[[882,18,12]]` parameters may already exist in the challenge database. No duplicate check was performed against the live `codes/` directory. The `[[132,2,14]]` code from Door 71 may also already be submitted.

**Gap 2.2e — k=2 is weak for `[[132,2,14]]`.** With only 2 logical qubits, this code encodes 1/66 of a logical qubit per physical qubit. The challenge's equivalent-rate metric g_k(f) = 1−(1−f)^(1/k) heavily penalizes low k. The impressive 106:1 block ratio against Gross shrinks to ~17.7:1 after k-normalization, and the Wilson intervals overlap at low physical error rates.

---

## 3. Surgical Round-2 Amplification Targets (Escaping the 672-Qubit Cyclic-Product Wall)

**Target:** n ≤ 288, k ≥ 12, d_circ ≥ 12, depth ≤ 6, thickness 2.

### 3.1 Why the cyclic-product wall is real

META-06 proves 672 is sharp for separate-axis cyclic products C_m × C_n with check weight ≤6. The mechanism: k = 2·dim(ker A)·dim(ker B), and d = min(d(ker A), d(ker B)). For k ≥ 12, need dim(ker A)·dim(ker B) ≥ 6. With d ≥ 12, both classical kernels need distance ≥12. The smallest cyclic codes with distance ≥12 and dimension ≥2 are roughly [24,2,12] or larger, forcing mn ≥ 12×28 = 336, hence n = 2mn ≥ 672.

### 3.2 The escape ansatz: non-Abelian metacyclic twisted lifts

The wall exists because A and B act on **separate axes** of an Abelian group. The escape: use a **non-Abelian group G** where A acts by **left** translation and B acts by **right** translation. Left and right translations commute in any group, so H_X·H_Z^T = 0 holds automatically without the separate-axis restriction.

**Concrete ansatz:** G = C_a ⋊_r C_b (metacyclic), |G| = ab. Define:
- A = Σ_{s∈S} λ(s)  (left translation by elements of S ⊂ G)
- B = Σ_{t∈T} ρ(t)  (right translation by elements of T ⊂ G)

Then H_X = [A | B], H_Z = [B* | A*] over the group ring F_2[G], and H_X·H_Z^T = AB + BA = 0 because left and right actions commute.

**Why this escapes 672:** In the Abelian separate-axis case, k = 2·dim(ker A)·dim(ker B) because the kernels are independent. In the non-Abelian left/right case, the kernel structure is different: ker(A) and ker(B) are subspaces of F_2[G] (dimension |G|), not tensor products. The dimension formula becomes k = 2·dim(ker A ∩ ker B) or similar, which can be larger for the same |G|.

**Connecting Door 74:** Door 74's vertex-symmetric Cayley graphs include metacyclic groups C_m ⋊ C_n (e.g., C_41 ⋊ C_40, C_70 ⋊ C_6, C_23 ⋊ C_22). The degree-diameter tables show these groups produce large, high-girth Cayley graphs. For the qLDPC construction, we need *small* metacyclic groups: C_12 ⋊ C_6 (order 72, n=144), C_8 ⋊ C_9 (order 72), C_6 ⋊ C_12 (order 72), C_4 ⋊ C_18 (order 72), C_16 ⋊ C_9 (order 144, n=288).

**Connecting META-07:** META-07 constructs Ramanujan Cayley graphs from weighing-matrix supports (orders 52–348). A Ramanujan Tanner graph ensures good expansion, which correlates with high distance. The weighing supports from META-07 can serve as the generating sets S, T for the left/right actions on a metacyclic group.

**Specific candidate:** G = C_12 ⋊_5 C_6 (order 72, the action r=5 mod 12). Then n = 2|G| = 144 data qubits. Choose S = {e, g, g^2} (left) and T = {e, h, h^2, h^3} (right) where g generates C_12 and h generates C_6. The left/right commutation gives CSS orthogonality for free. The Tanner graph is a Cayley graph of G × C_2 with degree |S|+|T| = 7. If the group and supports are chosen so that the classical kernels have distance ≥12, we get d_circ ≥ 12 at n=144, well under the 288 target.

**Depth consideration:** With |S|=3, |T|=4, row weight = 7, minimum depth ≥ 7 by degree. To hit depth ≤6, need |S|+|T| ≤ 6. Try |S|=2, |T|=4 (row weight 6, depth 6) or |S|=3, |T|=3 (row weight 6, depth 6). The scheduling must also satisfy the ordered-parity (holonomy) condition: for each length-2 path through a data qubit, the two gates must appear in a consistent order across both sectors.

**Thickness 2:** The Tanner graph of a group-algebra code with |S|+|T| = 6 is 6-regular bipartite. The bilayer prism decomposition from §5 (one matching per plane for one factor, two for the other) generalizes: partition the 6 matchings into two sets of 3, each forming a planar rotation system. The Euler characteristic check (V−E+F=2 per component) must be verified computationally.

### 3.3 Risk assessment

**Risk 3.3a:** The left/right commutation gives CSS orthogonality, but the *distance* formula for non-Abelian group-algebra codes is not k = 2·dim(ker A)·dim(ker B). The contraction argument of §5 relies on the tensor product structure U ⊗ W, which does not exist for a general non-Abelian G. A new distance lower-bound argument is needed.

**Risk 3.3b:** The hook-holonomy criterion (ordered parity of length-2 paths) must be re-verified for the non-Abelian schedule. In the Abelian case, paths are classified by group displacement v(e)v(f)^{-1}. In the non-Abelian case, the displacement depends on the order of multiplication, and the left/right distinction means paths through a data qubit involve one left and one right multiplication, which do not combine into a single group element.

**Risk 3.3c:** No computational search has been performed. The ansatz is theoretically motivated but completely unvalidated. The probability that a random metacyclic group with random supports yields d_circ ≥ 12 at n ≤ 288 is unknown and possibly very low.

---

## Summary of Adversarial Findings

| # | Finding | Severity |
|---|---|---|
| 1.1a | `[[882,18,12]]` has depth 7, not ≤6 | Medium |
| 1.1b | "Zero distance loss" is specific to cyclic products, not general | High |
| 1.1c | `[[1638,16,13]]` at n=1638 is practically irrelevant | Low |
| 1.2a | Lean criterion requires external upper witness; loop not closed in Lean | Medium |
| 1.2b | Bank model coupling to Python enumeration not formally verified | Low |
| 1.3a | 5,212 counts incidences, not distinct fault sets | Medium |
| 1.3b | "All schedules" overstates SAT refutation scope | Medium |
| 1.4a | Flagged-CSE saving is nonpositive for all real codes | High |
| 1.5a | ~20 of 40 Lean theorems are trivial/padding | Low |
| 1.5b | `bilayerEdgeColoring` includes irrelevant arithmetic conjuncts | Low |
| 1.6a | 672 wall is sharp only within separate-axis cyclic class | Medium |
| 2.2a | Circuit files not in Stim format | High (for submission) |
| 2.2b | d_circ not ranked by challenge | High (for impact) |
| 2.2c | No Monte Carlo noise simulation for product codes | High (for submission) |
| 2.2d | No duplicate check against live database | Medium |
| 2.2e | k=2 heavily penalized by equivalent-rate metric | Medium |
| 3.3a | Non-Abelian distance formula unknown | High (for round 2) |
| 3.3b | Holonomy criterion needs re-derivation for non-Abelian | High (for round 2) |
| 3.3c | Ansatz completely unvalidated computationally | High (for round 2) |
