# Ping-Pong Critique: Invisible Assumption Barrier Audit

*Adversarial review written before PR packaging. Every claim below was checked against the exact scripts and Lean file in this workspace, not against the report's prose alone.*

## 1. Verification Audit

### 1.1 Census numbers: one discrepancy in the prompt, report is correct

| Claim | Prompt says | Data says | Verdict |
|---|---|---|---|
| Source docs | 87 | 87 indexed rows in `private/sources.tsv`, 87 rows in `catalogue.csv`, 27,311 summed physical lines | **Confirmed.** 122 total TSV rows = 87 indexed + 34 empty + 1 scope response. |
| Obstruction lines | **205** | **198** distinct lines tagged `obstruction` (219 raw substring occurrences) | **Prompt is wrong. Report is right.** `catalogue.csv` obstruction column sums to 198; `locations.csv` has exactly 198 distinct `(study, source_line)` pairs tagged obstruction. The 219 figure counts multiple occurrences on the same line. The prompt's "205" matches neither metric. |
| Total passages | 3,713 | 3,713 data rows in `locations.csv` | **Confirmed.** |
| Appendix section counts | 15/13/17/15/17/2/8 | `grep -c '^## '` gives exactly 15/13/17/15/17/2/8, summing to 87 | **Confirmed.** |

### 1.2 Landau bracket $34.48812211044 \le W_* < 34.488145977$

**Confirmed by direct execution.** `verify_meta06_exact.py` prints `Landau [34.48812211044,34.488145977)` and the full output matches `R4.txt` byte-for-byte (SHA256 `dcaa9af1...`). The envelope check verifies: ascending crossings, dominance over all 10 lines at both endpoints of each of the 9 active pieces, the old 10 intervals independently, and that every line fails at the binding rational $r_0$ for $L = 34.48812211045$ (one ulp above the claimed floor).

**Boundary caveats:**
- The lower endpoint is sharp **only for this specific 10-measure envelope**. The verifier itself confirms that $L + 10^{-11}$ fails at $r_0$ for all lines. A new measure could raise the floor; the report says this explicitly ("The failing digit limits only this particular envelope") but the headline number can be misread as a universal constant.
- One of the ten lines is redundant (line index 3 is excluded from the active sequence `0,1,2,4,5,6,7,8,9`). The report discloses this. Not an overclaim, but the "ten measures" framing overstates the independent content: effectively nine.
- The upper bound $W_* < 34.488145977$ comes from a degree-156 sum-of-squares witness. The gap to the lower endpoint is $2.386656 \times 10^{-5}$. This brackets the infimum over all degrees but does not close it.

### 1.3 Spherical design multiplicity obstruction: $N < 1{,}326$ at strength 51

**Confirmed with a boundary caveat.** The verifier's `poles()` computes 26 bands $[676+25i,\ 700+25i]$ for $0 \le i < 26$, i.e. $N \in [676, 1325]$. The receipt lists 26 `1-a` values, last band $[1301, 1325]$. So the exclusion covers $676 \le N \le 1325$, which is exactly $N < 1326$ **in that range**.

**Boundary caveat (material):** $N \le 675$ is **not** covered by the band computation. It is excluded by the separate harmonic-dimension argument ($\sum_{i=0}^{25}(2i+1) = 676$ forces $N \ge 676$ for any equal-weight design at strength 51). The report states both pieces but they live in different proof modules. A reader who only runs `poles()` would miss the $N < 676$ case entirely. The combined claim "pole-pair + multiplicity $\ge 16$ forces $N \ge 1326$" is correct only when the dimension argument and the band computation are read together.

**Secondary caveat:** the multiplicity threshold is 16, and the verifier's `band()` uses `size=16` with the strict inequality `16 * t[0]**2 > h * inner(f,f,h)`. The negative control `reject(band, 1301, 1325, 15)` confirms that size 15 fails at the top band, so 16 is the tight integer threshold for this certificate. Good.

### 1.4 Sharp 672-data-qubit minimum in the cyclic product qLDPC family

**Partially confirmed by the verifier; the rest rests on report prose.**

What the verifier actually checks (`two_axes()`):
- Enumerates all 7,900 supports of weights 2, 3, 4 at lengths $n \in \{25, 26, 27\}$; confirms 73 have nullity $\ge 6$ but **all** have distance $< 12$. Matches the report table exactly.
- Confirms the construction factors: $(12, (0,1)) \to (1, 12)$ and $(28, (0,1,2,11)) \to (6, 12)$, giving $2 \cdot 12 \cdot 28 = 672$ data qubits.
- Confirms the schedule-matching combinatorial identities for weights 5 and 6.

What the verifier does **not** independently replay:
- The Gowers-style bound $G_j = \sum_{i=0}^{j-1} \lceil 12/2^i \rceil$ and the case split ($r \ge 2 \Rightarrow 2mn \ge 2G_2G_3 = 756$; $r = 1 \Rightarrow s \ge 6, m \ge 12, n \ge 25$). This is the load-bearing step that reduces "672 is minimal" to "only $n \in \{25,26,27\}$ need checking." It exists only as written proof in the report.
- The circuit-distance identity for separated axes (the tensor-kernel contraction argument). Also prose-only.
- The report itself discloses: "These arguments use the source product mechanism, without an independent replay of the large physical event files."

**Verdict:** the 672 figure is correctly computed and the finite exclusion is machine-checked, but the **minimality** claim depends on an unreplayed analytic reduction. Flag as "verified finite core + prose reduction," not "fully machine-verified."

### 1.5 Frozen-coloring extension obstruction + 13-edge minimum (304-edge graph)

**Confirmed.**

- Coloring: `ramsey()` finds 0 monochromatic 5-cliques, exactly $[1141, 1172]$ four-cliques, no one-vertex extension, in exactly 1,251 recursive calls. All four numbers match the report.
- Graph: `graph()` confirms 304 edges (608 directed), all codegrees $\le 2$, and the exact histogram $\{(16,3):20, (18,3):128, (19,3):192, (20,3):192, (22,3):512, (22,4):192\}$ over all 1,236 nonedges, with $C > 5m$ in every class. Matches the report table.
- The "6 deletions" bound follows from $C > 5m$: deleting 5 old edges hits at most $5m < C$ copies. The Lean theorem `defect_sum` formalizes the arithmetic implication (survivors $\le 298$). `six_possible` confirms 6 is arithmetically feasible.
- The "13 changed edges" figure is pure arithmetic on top: net $+1$ edge (304 to 305) with $\ge 6$ deletions forces $\ge 7$ additions, so $\ge 13$ total changes. Correct, but note it is a **lower bound derived from the deletion bound plus edge-count arithmetic**, not an independently searched minimum. The report's phrasing ("needs at least seven additions, or at least 13 changed edges in total") is accurate as a lower bound; it should not be read as "the minimum modification is exactly 13."

**Boundary caveat:** the coloring certificate is "for one fixed seed up to relabelling" (report's own words). It does not classify all 42-vertex colorings. The 1,251-node count is search-tree-size-dependent and implementation-specific; it is a receipt, not a invariant.

### 1.6 Lean file: 30 theorems, zero placeholders

**Confirmed.** `grep -c '^theorem '` gives exactly 30. The only regex hit for `sorry|admit|axiom|native_decide|unsafe` is the word "admits" inside a doc comment on line 270, not a tactic. Imports only `Init`. The proof receipt records toolchain 4.37.1, exit 0, 0 diagnostics, peak RSS 919,576 KiB.

**Caveat:** the Lean file proves **finite or conditional** statements (tiny finite separations, arithmetic implications). It does **not** formalize the Landau envelope, the spherical-design bands, the 672 minimality, or the graph histogram. Those live in the Python verifier and the report prose. The report's own proof-boundary section says this clearly. The headline "30 theorem declarations" should not be read as "the main quantitative results are formalized in Lean."

### 1.7 Mutation testing scope

The verifier rejects 229,568 one-bit archive changes (exhaustive over `seeds.json`) plus 824 targeted controls. **Caveat:** this covers bit-level robustness of one specific input archive against one pinned digest. It does not cover simultaneous replacement of data and digest, or semantic edits to the verifier itself. The report discloses this. Adequate as stated; do not oversell as "tamper-proof."

---

## 2. Ping-Pong Action Plan: Breaking the Invisible Wall

The report's own thesis is that the recurring failure mode is **retaining the wrong information invariant** and then searching deeper inside the resulting quotient. The three experiments below are ranked by (a) mathematical guarantee that changing the invariant unlocks new territory, and (b) concreteness of the first executable step.

### Top 3 barrier-breaking experiments

#### Experiment 1: Non-cyclic / twisted lifts escape the 672-qubit cyclic product floor

**The wall:** The 672-data-qubit minimum is proven **only** for independent binary *cyclic* axes (square circulant checks $A, B$). The minimality reduction ($G_j$ bound, $r=1$ case split, $n \in \{25,26,27\}$ exclusion) all presuppose the circulant structure. The report itself flags that the circuit-distance identity "needs the separated axes."

**The invariant change:** Drop cyclicity. Allow **twisted** (non-circulant) binary checks, or non-free group actions on the axis, or non-product (genuinely coupled) check matrices. The retained invariant changes from "circulant kernel dimension + circuit distance" to "general binary check matrix with row weight $\le 6$."

**Why this is guaranteed to unlock new territory:** The 672 floor is an artifact of the circulant restriction, not of the capacity/distance targets themselves. The report proves the targets are *achievable* at 672 in the cyclic class; it nowhere proves 672 is minimal over **all** weight-6 qLDPC families. Any non-cyclic construction with $2mn < 672$ meeting $k \ge 12$, $d \ge 12$, row weight $\le 6$ immediately beats the cyclic floor. The search space is strictly larger and the old exclusion proof does not transfer (the $G_j$ puncturing argument and the support enumeration both use cyclic structure essentially).

**First concrete step:** Take the $12 \times 28$ cyclic construction that attains 672. Apply a random signed permutation to the rows of one circulant factor (breaking cyclicity while preserving row weight). Recompute kernel dimension and distance by exact binary elimination (the verifier already has `cyclic()`; generalize it to arbitrary binary matrices). If any single twist preserves $k \ge 12$, $d \ge 12$ at $2mn < 672$, the cyclic floor is broken. Stop condition: either find a sub-672 witness or prove that row-weight-6 + distance-12 forces circulant structure (which would itself be a strong new theorem).

#### Experiment 2: Non-free orbits / integral cardinality constraints escape the spherical-design multiplicity obstruction

**The wall:** At strength 51, pole-pair + all remaining heights having multiplicity $\ge 16$ forces $N \ge 1326$. The proof subtracts the two poles and runs a positive-functional argument on the residual measure. It assumes the residual heights can be treated as a positive quadrature with the pole masses removed.

**The invariant change:** Stop treating orbit structure as "free orbits + an exceptional pole pair." Allow **non-free orbits with nontrivial stabilizers** and **integral cardinality constraints** (orbit sizes must divide the group order; multiplicities must be integers summing to $N$). The retained invariant changes from "real-valued positive measure on squared heights" to "integer-valued orbit-count vector compatible with a specific group action."

**Why this is guaranteed to unlock new territory:** The multiplicity-16 obstruction is a *real-relaxation* bound. It proves that no **real** positive measure with the pole masses removed can have all multiplicities $\ge 16$ below $N = 1326$. But actual designs have **integer** multiplicities constrained by orbit sizes. A non-free orbit (e.g. a point on a rotation axis with a stabilizer of order $> 1$) can realize a multiplicity pattern that no free-orbit decomposition can. The real relaxation throws away exactly the integrality that a non-free orbit exploits. The report's own Stage-B framework says: "Impose one residue or consecutive-integer inequality. An integral excluded true object invalidates the cut."

**First concrete step:** At strength 5 the icosahedron already escapes the equal-height restriction (report confirms this). Scale up: take strength 51, fix a specific axial group (say order-$m$ rotation about the pole axis), enumerate **all** orbit-type decompositions (pole pair + free orbits + fixed-axis orbits + generic-stabilizer orbits) with total $N < 1326$, and for each solve the exact moment equations over $\mathbb{Q}$ (the verifier's `small_design()` already does exact moment checking in $\mathbb{Q}[\phi]$; generalize the field). The integer orbit-size constraints may admit a solution that the real multiplicity-16 relaxation excludes. Stop condition: either find an integer-feasible orbit decomposition below 1326 (breaks the wall) or prove the integer constraints are already implied by the real relaxation (closes the gap).

#### Experiment 3: Breaking the 13-edge basin wall in the extremal graph

**The wall:** For the 304-edge, 56-vertex, codegree-$\le 2$ graph, any 305-edge neighbor needs $\ge 6$ deletions and $\ge 7$ additions ($\ge 13$ changed edges). The proof: every nonedge creates $C$ forbidden $K_{2,3}$ copies, each old edge appears in at most $m$ of them, and $C > 5m$ everywhere, so 5 deletions cannot hit all copies.

**The invariant change:** The proof treats old edges as **frozen** and counts mandatory deletion sets per nonedge independently. Change the invariant from "per-nonedge deletion lower bound" to **joint deletion set cover**: a single old edge can appear in copies from *multiple* nonedges simultaneously, and the hitting-set problem across all 1,236 nonedges jointly may have a smaller solution than the per-nonedge bound suggests. Equivalently: stop reasoning per-nonedge and reason about the **global** hitting set.

**Why this is guaranteed to unlock new territory:** The per-nonedge bound $C > 5m$ proves that *for each nonedge individually*, 5 deletions are insufficient **if that nonedge is the only one added**. But a 305-edge graph adds one edge and deletes six; the six deletions must simultaneously hit the copy-sets of the *added* edge. The per-nonedge analysis already accounts for this (it computes $C, m$ per nonedge). The genuine opening is different: the bound $C > 5m$ uses $m = \max$ copies per edge. If the *distribution* of copy-counts across edges is highly nonuniform, a weighted hitting set could do better than the uniform $5m$ bound suggests. The invariant change is from "uniform cap $m$" to "the actual copy-incidence matrix."

**First concrete step:** Extract the full copy-incidence matrix (1,236 nonedges $\times$ 304 old edges, entry = number of forbidden copies containing that edge for that nonedge) from the verifier's `graph()` function (it already computes `degree` dicts per nonedge). Solve the minimum hitting set exactly (ILP or SAT) for each nonedge: what is the true minimum number of old edges whose deletion makes adding that nonedge $K_{2,3}$-free? If any nonedge has minimum hitting set $< 6$, the "6-deletion" bound is not tight and the 13-edge wall cracks. If all are exactly $\ge 6$, the bound is tight and the wall is real. Either result is publishable. Stop condition: exact hitting-set number per nonedge, compared against the $C > 5m$ lower bound.

---

## Summary scorecard

| # | Claim | Status |
|---|---|---|
| 1 | 87 docs / 27,311 lines | Confirmed |
| 2 | "205 obstruction lines" (prompt) | **Wrong: 198 lines / 219 occurrences** |
| 3 | 3,713 passages | Confirmed |
| 4 | Landau $[34.48812211044, 34.488145977)$ | Confirmed, sharp only for this envelope |
| 5 | Design obstruction $N < 1326$ at strength 51 | Confirmed for $N \in [676, 1325]$; $N < 676$ needs separate dimension argument |
| 6 | 672-qubit cyclic minimum | Finite core machine-checked; minimality reduction is prose-only |
| 7 | Frozen coloring unextendible (1,251 calls) | Confirmed, single seed only |
| 8 | 13-edge minimum modification | Correct as lower bound (6 del + 7 add); not an exact minimum |
| 9 | 30 Lean theorems, 0 placeholders | Confirmed; finite/conditional only, not the headline numbers |
| 10 | 229,568 bit-flip rejections | Confirmed; scoped to one archive + pinned digest |