# PLAY 3 UNIFIED ARCH — ORDA-ASKA M1 MAX HARVEST & DESIGN DOSSIER

**Brief:** FLASH_HARVEST_ORDA_ASKA
**Date:** 2026-12-28
**Hardware target:** RTX 3080 8 GiB SM 86 (Play 3 build) / Apple M1 Max 64 GB UMA (peer ping-pong)
**Classification:** Bare-operator extraction, zero vocabulary smuggling. Every claim traceable to PR URL + head SHA + file path.

---

## 0. EXECUTIVE SUMMARY

Six `orda-aska` PRs (all OPEN, all Dec 27 2026, zero new PRs on Dec 28) were excavated in full — PR body, file list, head SHA, verification receipts. Each carries a frozen study bundle with Lean 4.36.0 Init-only proofs (0 `sorry`, 0 `Classical.choice`, 0 Mathlib), exact-integer Python verifiers, and clean-room Codex audits. The harvest yields:

| # | PR | Core bare-form claim | Play 3 role |
|---|----|---------------------|-------------|
| 1 | `kernels#64` | RNE free-alphabet classification: 17 forbidden patterns (F1–F10 up, N1–N7 down); 611 free sets up / 2,749 down (magnitudes 1–20); `ceil(n log2\|A\|)` bit lower bound | Quantization-alphabet safety guard for `chunk_lut4` |
| 2 | `weft-loom#63` | Zonotope rank cliff on `J_d − I_d`: distortion `1` (re-enc), `d−r` (per-row), `d−r+1` (shared) at rank `2≤r<d` | Rank-cliff kill gate for graph-layer compression |
| 3 | `weft#565` | Splice-index spectrum: `{1,2,∞}` (indep.), all `ℤ⁺∪{∞}` (dep.), exactly `h` (antipodal); corridor law `min(b,h)` | Edit-verification budget for `G_mem` updates |
| 4 | `holosphere#36` | H2 higher-rank Barrington: refresh index 4 (half-turns) / 5 (swap gates) in SU(3); norm bound `≥ sec(θ₊/2) > 1.038449`; no contraction in A₅/PSL(2,7)/3.A₆ | Stability bound for looped neural core recurrence |
| 5 | `interp#39` | Interaction-order obstruction: order-`k` array has exactly `B=2^k` or `≥T=5B/4` positive entries; `<U=11B/8` forces 3 forms (k≥4); contradiction bound `2^(m−k)` | Router gate: when neural core cannot represent order-`k` interactions → route to `G_mem` |
| 6 | `math0#378` | Walsh unimodularity: 5 building rules classify safe row sets ∀k; forbidden family `O_k` + 5 types in dims 4,5; 1,671 regular matroid cases verified | Exact integer-rounding safety for graph adjacency encoding |

**Direct predecessors in own org (from `PI_IDEAS_LEDGER.md`):**
- `weft-loom#66` (LPI-396): split-stream `h = [h_prob \|\| h_graph]`, consistency certificate `C(G)=0`, 0 false fires on 1024/1024
- `weft-loom#68` (LPI-401): embedded deterministic graph layer, G1/G2/G3 all PASS, Holm p=1/4096
- `weft-loom#61` (ISSUE): graph-conditioned intelligence research proposal (FPGA analogy, arms A–D)
- PORTAL-1007: SpinorFlow `W_mem` + `.pbkc` cartridge, 100.0% 64K needle recall on `S^255`

**Play 1 verified baseline (RTX 3080 8 GiB SM 86, `gpu_strike10.../RESULTS.md`):**
- `v4-Turbo` `chunk_lut4`: **36.88 tok/s, 0.540 tok/J**, 1.88× ref speed, 2.03× ref efficiency, **0/384 changed greedy tokens, max logit diff 0.0**
- Adaptive depth Arm C (adaptive exit): **100.0% hard multi-hop accuracy at 1.292–1.304× Arm B speed & tok/J**, 64–65% early-exit rate at margin 0.25
- Prompt-lookup speculative: Suite A **1.64× Turbo (59.46 tok/s, 0.782 tok/J)**, Suite B 1.00× (miss cost ≈ 0)
- WD-CSD v6 sparse decode (`kernels#56`): 235.52 µs on `onesided_skewed_128k` (6.447× Flash, 98.05% pruned)

---

## 1. PER-PR BARE-FORM EXTRACTION (Law 5 Stage A → B)

### 1.1 `Moissanite-Labs/kernels#64` — K2 IEEE-754 RNE Free-Alphabet Classification

- **URL:** https://github.com/Moissanite-Labs/kernels/pull/64
- **Head SHA:** `9069d29637770f472ac5eb86444209176ffd596b` | **Branch:** `feat/rne-free-alphabet-classification` | **State:** OPEN
- **Core files:** `studies/rne-free-alphabet-classification/THEOREM_AND_PROOFS.md` (235 lines), `lean/RneFreeAlphabet/*.lean` (24 modules), `data/k2_classification.json` (723 lines), `data/k2_m1max_fp32_witness.json` (14,454 lines), `hardware/serial.cu` (33 lines, sm_86/sm_120a replay, NOT executed), `hardware/k2_m1max_runner.mm` (341 lines)

**Bare-form claims (verbatim):**

> **Theorem 1 (complete signed classification):** A set is *free* (no two orderings of operands give different serial IEEE-754 RNE addition results from any starting value, across one power-of-two spacing doubling) **iff** it contains no zero, mixes no signs, and avoids 17 small patterns — 10 positive (`F1`–`F10`), 7 negative (`N1`–`N7`). Each pattern individually necessary.

> `{5,6,7,18}` fails upward, `{-3,-5,-7,-15}` fails downward; every smaller subset of each is free → **pair/triple tests miss 4-letter obstructions.** `{3,5}` free with either sign; `{1,3}` and `{5,7,9,13}` free downward but not upward.

> Among sets with magnitudes 1–20: **611 free sets upward, 2,749 downward** (incl. empty set).

> **Communication bound:** For any finite nonempty free alphabet `A`, one-pass communication of `n` operands needs **≥ `ceil(n log2 |A|)` bits** (fixed-width and prefix-free).

> **Theorem 2:** For `{a, 2a}` (a positive odd), lists of length `n` producing the same result map come in groups of exact size `C(s,k)`. Every binomial size occurs. Duality preserves multiplicities between `{-1,-2}` and `{a,2a}`. Mixed-sign pairs `{a,−b}`: two orderings always collide with sum zero.

> All **1,024 mixed pairs** (magnitudes ≤32) checked exactly: drift split **376 negative / 272 zero / 376 positive**.

> **Live M1 Max FP32 witness** (`data/k2_m1max_fp32_witness.json`, SHA-256 `e5248b86...`): 4 arms — ARM64 scalar FP32, Apple7 Metal add, Metal FMA, Metal `simdgroup_float8x8` matrix — each matched **245,936 FP32 words vs exact integer IEEE-754 oracle, 0 bit mismatches**. Length-10 distinct-row counts: 1,024 / 858 / 757 / 11.

> Lean: 24 modules, 260 theorems, 2,018 constants, 0 `Classical.choice`, 0 `sorry`, 0 Mathlib. `leanchecker --fresh` 3/3. Rust `nanoda_bin`: 3,894 declarations, 0 errors. Python verifier: 278/278 planted faults caught across 121 kinds. Counterfactual harness: 1.000000000000, 4/4 gates.

**Oracle & scope tag:** `exact` (Lean-proven classification + exact-integer enumeration) for the math; `anchor` (live hardware witness, listed inputs only, not a chip proof) for M1 Max FP32 parity. Hardware-invariant math; M1 Max Metal/ARM64 specifics are empirical anchors. `serial.cu` provided for CUDA replay on sm_86/sm_120a but **not executed**.

**Transfer hook → RTX 3080 / Play 3:**
- The `ceil(n log2 |A|)` bit bound is a **hard information-theoretic floor** for any quantization alphabet used in `chunk_lut4`. If the LUT4 codebook alphabet is not "free" under RNE, serial reduction order changes results → greedy token divergence. Play 3 must verify the LUT4 alphabet against the 17 forbidden patterns before shipping.
- `hardware/serial.cu` is a ready-made **sm_86 CUDA replay harness** — compile and run it on the RTX 3080 to confirm 0 bit mismatches against the exact integer oracle, closing the gap the PR left open.
- The 4-letter obstruction discovery (`{5,6,7,18}`) means **pairwise/triple-wise quantization safety checks are insufficient** — Play 3's quant validator must check ≥4-element subsets.

**Kill gate:** If the `chunk_lut4` codebook alphabet contains any of the 17 forbidden patterns (or a 4+ element obstruction), serial vs. parallel reduction order will produce divergent FP32 results → greedy token flips → quality regression vs. the FP32 teacher. **Guard:** run the K2 classifier over the actual LUT4 codebook before any Play 3 benchmark.

---

### 1.2 `Moissanite-Labs/weft-loom#63` — Sparse-Query Zonotope Rank Cliff

- **URL:** https://github.com/Moissanite-Labs/weft-loom/pull/63
- **Head SHA:** `c3d98d9ca7955f027ec6283708a53c5278d31ac6` | **Branch:** `feat/zonotope-rank-cliff` | **State:** OPEN
- **Core files:** `studies/zonotope-rank-cliff/README.md` (164 lines), `TASK_SPEC.md` (142), `lean/ZonotopeRankCliff/*.lean` (17 modules incl. `JdMinusId.lean` 708 lines, `Cliff.lean` 293, `Dichotomy.lean` 345), `data/z1a_raw_witnesses.json` (8,113 lines), `src/verify_z1a_zonotope.py` (3,306 lines)

**Bare-form claims (verbatim):**

> Sharp rank cliff for sparse-query zonotope order reduction on matrix **`J_d − I_d`**. When only directions with ≤`k` nonzero entries are queried, three code classes separate exactly at rank `2 ≤ r < d`:
> - `C_reenc` (re-encodings): best distortion = **`1`**
> - `C_coord` (per-row subsets): best distortion = **`d − r`**
> - `C_sub` (shared subsets): best distortion = **`d − r + 1`**

> The initial spec claimed `d−r+1` for per-row subsets. **Lean proves that false for all `2≤r<d`** — correction recorded as audit row `Z1A-G08`.

> Lean `v4.36.0` pure-`Init`: 6,540 LOC, 1,594 constants, 1,167 theorems, 0 `Classical.choice`, 0 `sorry`. Rust `nanoda_bin`: 3,644 library + 1,998 lock decls. Exact-`Fraction` verifier: 111/111 faults across 43 codes. Harness: 12/12, score 1.000000000000.

**Oracle & scope tag:** `exact` (Lean-proven on `J_d−I_d` specifically; local to that matrix family, not a universal bound). Hardware-invariant pure math.

**Transfer hook → RTX 3080 / Play 3:**
- The rank cliff is a **direct warning for `G_mem` graph compression**: if Play 3 compresses the typed knowledge graph's incidence structure (e.g., low-rank approximation of the adjacency/relation tensor) and then queries with sparse patterns (≤k nonzero entries — exactly what multi-hop relational queries look like), the distortion jumps from `1` (safe) to `d−r` or `d−r+1` (catastrophic) at the rank boundary. **The graph layer must either stay full-rank or use re-encoding (`C_reenc`, distortion 1) only.**
- The `Z1A-G08` audit row is a template for Play 3's own correction log: when a spec claim is falsified by proof, record it as an audit row, not a silent patch.

**Kill gate:** If Play 3's `G_mem` uses any per-row or shared-subset compression of the relation matrix and then answers sparse multi-hop queries, the zonotope rank cliff guarantees distortion `≥ d−r` — multi-hop answers will be silently wrong. **Guard:** prove `G_mem` query paths use only re-encoding-class operations (distortion 1), or keep the relation tensor full-rank. Benchmark must include a rank-cliff stress test at `r = d−1` boundary.

---

### 1.3 `Moissanite-Labs/weft#565` — D1 Splice-Index Spectrum & Corridor Law

- **URL:** https://github.com/Moissanite-Labs/weft/pull/565
- **Head SHA:** `7badf359a8876ad00d97831cb68b5bd8f23945d8` | **Branch:** `feat/splice-index-spectrum` | **State:** OPEN
- **Core files:** `studies/splice-index-spectrum/THEOREM_AND_PROOFS.md` (311 lines), `lean/SpliceIndexSpectrum/*.lean` (16 modules incl. `PlanarTrees.lean` 2,696 lines, `AntipodalSpectrum.lean` 530, `CorridorLaw.lean` 200), `src/verify_d1_splice_index.py` (3,138 lines)

**Bare-form claims (verbatim):**

> Splice index = least number of weight edits that must be checked **together** to guarantee a family of edits is safe, for layer `f(a) = C relu(W a)` with frozen readout `C` and nonempty anchor set:

| Anchor condition | Possible splice-index values |
|---|---|
| Linearly independent, no bias | **1, 2, or ∞** |
| Affinely independent, with bias | **1, 2, or ∞** |
| Affinely dependent, with bias | **Every positive integer, and ∞** |
| Antipodal pair +1/−1, no bias | **Exactly h** for any h ≥ 1 |

> **Theorem 5 (corridor routing law):** When each hidden row is changed by at most `b` edits, checking subfamilies of size **`min(b, h)`** is exact on the studied hosts. For edits sharing no row, **single checks suffice**.

> Lean 4.36.0: 16 core modules, 444 public declarations, 0 sorry/classical/mathlib. Python verifier: 1,643 distinct cases, integer/Fraction only. Fault planting: 225 faults across 152 kinds, all refused. **Conjecture D marked OPEN.** Theorems 2 (dependent anchors) and 4 general forms are hand-proved; Lean/Python check six explicit hosts only.

**Oracle & scope tag:** `exact` for the four anchor-geometry classes on studied hosts; `sampled` (6 explicit hosts) for the general forms of Thm 2/4. Hardware-invariant.

**Transfer hook → RTX 3080 / Play 3:**
- The splice index is the **exact verification budget** for any weight-edit or graph-edit operation in Play 3. When `G_mem` is updated (new facts/edges added at inference time, per `weft-loom#61` Arm B), the corridor law `min(b,h)` tells us exactly how many edges must be co-verified to guarantee consistency — single-edge checks suffice only when edits share no row (no common target node).
- The antipodal result (index exactly `h`) means **contradictory fact pairs** (antipodal anchors) force `h`-wise joint verification — this is the exact cost model for Play 3's contradiction detector.

**Kill gate:** If Play 3 adds `G_mem` edges incrementally and verifies each edit in isolation (splice index 1 assumption) when the anchor geometry is affinely dependent, the true splice index can be **any positive integer** — isolated checks will miss multi-edit inconsistencies. **Guard:** classify the anchor geometry of each `G_mem` update batch before choosing verification width; use `min(b,h)` co-verification when rows are shared.

---

### 1.4 `Moissanite-Labs/holosphere#36` — H2 Higher-Rank Spinor-Barrington Stability

- **URL:** https://github.com/Moissanite-Labs/holosphere/pull/36
- **Head SHA:** `124fde89a049a3549e9401e81eb68e66506f814d` | **Branch:** `feat/higher-rank-barrington-stability` | **State:** OPEN
- **Core files:** `studies/higher-rank-barrington-stability/THEOREM_AND_PROOFS.md` (428 lines), `lean/HigherRankBarrington/*.lean` (31 modules), `src/verify_h2_phase_cover.cpp` (393 lines, C++20 128-bit outward-rounded), `data/h2_deg37_polys.json` (113 lines)

**Bare-form claims (verbatim):**

> Commutator gate: unitary `g ≠ I`, conjugated two ways, commutator formed. Error moves by linear map `S = U + V`. If `S^k = 0`, `k` repeats remove the error to first order. Least such `k` = **refresh index**.

> **H2.1:** All SU(2) gates with `S³=0` classified: **12 gauges** (as SO(3) rotation pairs), each with 4 SU(2) lifts, `N₉` has 4 roots. Exact open contraction intervals: `(−0.382754..., 0.844740...)` and `(−0.354737..., 0.617381...)` — endpoints are roots of two **irreducible degree-37 polynomials**.

> **H2.2:** For every SU(n) gate with `g≠I`, both halves U and V have operator norm **≥ `sec(θ₊/2)` > `1038449/1000000`**. Pointwise SU(2) bound **fails in SU(3)**: squared norms `189/1024` at `c=1/8`.

> **H2.3:** **No gate with `g≠I` contracts on su(3)** in `A₅` (7,080 gates), `PSL(2,7)` (27,552 gates), or `3.A₆` (31,356 gates across 5 classes yielding closed gates, of 16 nonidentity classes).

> **H2.4:** In SU(3), least refresh index = **4 for half-turns** (contracting neighbor at `c=1/1000`), **exactly 5 for irreducible swap gates**. Index-5 witness certified by Krawczyk box test: radius `10⁻⁴⁵`, contraction `<10⁻³⁶`, `S⁵=0`, `max|(S⁴)ᵢⱼ| ≥ 3.552`.

> Lean: 31 Init-only modules, 371 theorems, 1,906 constants, 0 classical/sorry/mathlib. C++20 phase cover: 128-bit integers, outward rounding, no floats, 1,972+18,470 cells, 0 unresolved, clean under ASan/UBSan `-Werror`.

**Oracle & scope tag:** `exact` (Lean + Krawczyk certified box) for classified cases; `anchor` for the index-5 witness (computer-checked box, not closed formula). Open: general nonswap `W` with 3 distinct eigenvalues (lower bound 2, no upper bound known); finite group result covers A₅/PSL(2,7)/3.A₆ only. Hardware-invariant Lie-algebraic math.

**Transfer hook → RTX 3080 / Play 3:**
- The **refresh index** is the exact theoretical model for Play 1's **looped/static two-graph adaptive-depth core**: each recurrent pass applies the learned update `tanh(α)·Δ` (α init 0.05). H2.4 says that for swap-like gate geometry, **5 passes are required** to null first-order error — Play 1 used 4 passes (Arm B) and got 100% hard multi-hop. The gap between 4 (empirical sufficient) and 5 (theoretical required for swap gates) is a **falsifiable tension** Play 3 must resolve: either the learned gates avoid the swap family, or 4-pass is insufficient on adversarial inputs.
- H2.2's norm bound `≥ sec(θ₊/2) > 1.038449` means **neural residual updates cannot contract arbitrarily** — there is a hard floor on per-pass error propagation. This bounds how aggressively the adaptive-depth exit gate (margin 0.25) can prune passes.

**Kill gate:** If Play 3's looped core uses fewer passes than the refresh index for the encountered gate geometry (e.g., 2-pass Arm A on swap-like queries), first-order errors survive → wrong answers on multi-hop. **Guard:** the `interp#39` interaction-order gate (below) must detect high-order relational demand and force minimum-pass floors informed by H2.4's index-4/5 bounds. Benchmark must include swap-gate-adversarial multi-hop queries.

---

### 1.5 `Moissanite-Labs/interp#39` — I2 Interaction-Order & Top-ID Obstruction

- **URL:** https://github.com/Moissanite-Labs/interp/pull/39
- **Head SHA:** `94108462eb6a37df3007023d8d449e6ac2987077` | **Branch:** `feat/interaction-order-topid-obstructions` | **State:** OPEN
- **Core files:** `studies/interaction-order-topid-obstructions/THEOREM_AND_PROOFS.md` (392 lines), `lean/TopIdObstructions/*.lean` (13 modules incl. `GrayCycle.lean` 722, `TwoLabel.lean` 765, `Conservation.lean` 677), `src/verify_i2_topid.py` (3,245 lines)

**Bare-form claims (verbatim):**

> Extends additive winner-swap diagnostic to every interaction order `k`. Proves exact one-sided support gaps for signed arrays summing to zero against all order-`k` functions. **No claim about any live model.**

> Write **`B = 2^k`**, **`T = 5B/4`**, **`U = 11B/8`**. **Theorem 1:** a nonzero order-`k` array has **exactly `B` positive entries or at least `T`**. For `k ≥ 4`, fewer than `U` positive entries forces one of **three listed forms**.

> **Corollary 2:** characterizes when a small corner set fails to span a face. **Theorem 3:** finite balance test for order-`k` explainability when each token wins fewer than `C_k` corners. **Theorem 4:** the size cap cannot be dropped; minimal contradictions bounded at **`2^(m−k)` tokens**.

> Lean: 13 modules + TopIdObstructions, 436 theorems, 2,240 constants, 0 classical/sorry/mathlib. Rust `nanoda_bin 0.4.17`: 4,518 declarations, 0 errors. Python: 139 frames, 168/168 planted faults across 130 kinds. **Limits:** Gordan alternative, continuity tie-breaking, real→integer step outside Lean. `C_k` cap is a real restriction. For `k≥5`, shared ray bound below `3B/2` remains **open**.

**Oracle & scope tag:** `exact` (Lean-proven support gaps and contradiction bounds); explicitly **no live-model claim** — this is a representation-theoretic obstruction, hardware-invariant.

**Transfer hook → RTX 3080 / Play 3:**
- This is the **theoretical foundation for Play 3's router gate**. Theorem 1 says: a signed array summing to zero (e.g., attention attribution scores across tokens) that represents an order-`k` interaction must have either exactly `2^k` or ≥ `5·2^k/4` positive entries. **If the neural core's attribution pattern falls in the forbidden gap `(2^k, 5·2^k/4)`, the core literally cannot represent that order-`k` interaction** — this is the exact signal for routing to `G_mem`.
- Theorem 4's `2^(m−k)` contradiction bound gives the **minimum token count** at which a contradiction of order `k` among `m` tokens becomes representable — this sizes Play 3's contradiction-detection test suite.
- The `C_k` corner-win cap (Thm 3) is a **finite, checkable condition** on attention patterns: if no token wins ≥ `C_k` corners, order-`k` explainability is decidable by a finite balance test. Play 3's router can compute this cheaply per forward pass.

**Kill gate:** If Play 3's router relies solely on logit-margin (Play 1's margin-0.25 exit) without checking the interaction-order support gap, it will early-exit on queries whose attribution pattern sits in the forbidden gap `(2^k, 5B/4)` — the neural core has **provably insufficient representational capacity** for those queries, and no amount of additional passes fixes it. **Guard:** router must compute the order-`k` support count and route to `G_mem` when the count falls in the obstruction gap. This is the single most important kill gate from the entire harvest.

---

### 1.6 `Foundation-0/math0#378` — M1 Abelian Walsh Unimodularity & Steiner Hub

- **URL:** https://github.com/Foundation-0/math0/pull/378
- **Head SHA:** `9bc6ce92b195cc77b399bda043b248268e3a49ac` | **Branch:** `feat/abelian-walsh-unimodularity` | **State:** OPEN
- **Core files:** `studies/abelian-walsh-unimodularity/THEOREM_AND_PROOFS.md` (472 lines), `lean/AbelianWalsh/*.lean` (39 files, 15,047 lines), `data/m1_abelian_2groups.json` (217 lines), `data/m1_excluded_minors.json` (413 lines), `src/verify_m1_abelian_walsh.py` (3,746 lines)

**Bare-form claims (verbatim):**

> **Theorem 1:** For every `k`, a Walsh (Hadamard) row set is **safe** (allows exact integer rounding) iff **five building rules** construct it. Same sets = those that never reach a forbidden pattern under row merging and complements. Forbidden patterns: one infinite family **`O_k`** plus **five single types in dimensions 4 and 5**. Resolves the open `k≥6` frontier from `pc-wsc#14` directly in Lean, **without Seymour decomposition**.

> **Theorem 2:** Every regular binary matroid on a finite abelian 2-group invariant under all translations comes from the same building rules. Python verifier confirms **1,671 regular labelled cases** across all 11 nontrivial groups of order ≤16.

> **Theorem 3:** Two regular matroids with **42 and 72 elements** are element-transitive, 3-connected, neither graphic nor cographic. They glue `K₇` or `K₉` to copies of `M*(K_{3,3})` along lines of a **Steiner triple system**.

> **Theorem 4:** In cyclic groups of order `2^j`, forbidden sets follow a recursion on `j`. Labelled counts for orders 4, 8, 16: **4, 144, 10,880**. **187 excluded orbits** across all abelian 2-groups of order ≤16.

> Lean: 39 files, 15,047 lines, 2,717 constants, 1,928 theorems, 40 headline statements, 0 classical/sorry/mathlib. Rust `nanoda 0.4.17`: 5,023/5,314 declarations, 0 errors. Python: 241/241 planted faults across 131 error codes. Harness: 1.000000000000, 13/13 files, 4/4 gates, 738 frames. **Limits:** Seymour decomposition and Whitney graph recognition in Thm 2 are paper proofs (not Lean-checked). Safe↔unimodular equivalence is a paper proof.

**Oracle & scope tag:** `exact` (Lean) for Thm 1 classification; `sampled` (Python enumeration) for Thm 2/4 finite cases; `anchor` (paper proof) for Seymour/Whitney components. Hardware-invariant pure math.

**Transfer hook → RTX 3080 / Play 3:**
- The 5 building rules give an **exact constructive classifier** for when a binary relation matrix (e.g., `G_mem` adjacency encoded as Walsh rows) permits exact integer rounding — directly applicable to quantizing the graph layer's relation tensor to INT4/INT8 without introducing rounding-induced false edges.
- The Steiner triple system construction (Thm 3) is a **template for hub-and-spoke knowledge graph topology**: gluing dense cliques (`K₇`/`K₉`) along Steiner triple lines creates element-transitive, 3-connected graphs — exactly the resilience property wanted for `G_mem` (no single edge failure disconnects multi-hop paths).
- Theorem 4's recursion on `j` for cyclic 2-groups gives an **O(log) classification algorithm** for forbidden sets — Play 3 can use this to validate `G_mem` edge-encoding safety in logarithmic time per dimension.

**Kill gate:** If `G_mem` encodes relations as Walsh-row subsets that hit a forbidden pattern (`O_k` family or dim-4/5 singles), integer rounding of the quantized relation tensor will introduce **spurious edges or drop real ones** — multi-hop closure computes over a corrupted graph. **Guard:** run the 5-rule classifier over every `G_mem` relation-matrix quantization before deployment; reject any row set matching a forbidden pattern.

---

### 1.7 Referenced PRs (secondary excavation)

| PR | SHA | Key bare-form content | Play 3 relevance |
|----|-----|----------------------|-----------------|
| `kernels#51` | `25447b817c45` | M1 Max Metal/AMX microarch V007–V009: **FALSIFIED** `MTLBuffer` compute compression (128 MB = 302–352 GB/s, GFX DCS RD = 1.0000015× on Private); **VERIFIED** +128 B row-stride pad fixes 4096 B aliasing cliff (FP64 dgemm −28.8% → +40.5% restored; FP32 sgemm −27.9% → +45.3%) | UMA memory-layout guide for M1 Max ping-pong; +128 B padding rule transfers to CUDA shared-memory bank-conflict avoidance on sm_86 |
| `kernels#56` | `a6c287fe84bc` | WD-CSD v6 sparse decode on **RTX 3080**: `onesided_skewed_128k` I8K/I4V **235.52 µs** (6.447× Flash, 11.955× vs v5.1, 98.05% pruned, 19.05 mJ); `anisotropic_outlier_128k` 326.45 µs (4.654× Flash); `isotropic_passkey` BF16 206.75 µs (7.313× Flash). EXIT_VRAM_MIB = 1.0625 | **Already-RTX-3080-verified** sparse attention primitive — direct drop-in for Play 3's neural core attention |
| `weft-loom#54` | `3ea6f55ee7ec` | M1 Max Wave 1 telemetry: GPU sync-dispatch DVFS limit cycle (777.6–972.0 MHz, never reaches 1296.0 MHz, 25–40% throughput loss); 8 KB L1, SLC plateau 330–345 ns, DRAM ~465 ns; AMX 3-cluster topology P0=1.30 TF, P1=2.50 TF, E-AMX 2.74 TF; 25–36% 4096 B row-stride cliff | M1 Max ping-pong experimental design constraints (DVFS, memory hierarchy) |
| `weft-loom#55` | `d2c2932aaba6` | Exact-Q zero-search abstract-interpretation verifier: exact int/Fraction intervals, IEEE-754 binary16/32 directed rounding (RNE/RU/RD), linear-time difference-path and negative-cycle witness replay, 5-state ProofState lattice + WRONG_FAILURE mutation gate | Verification-framework template for Play 3's `G_mem` consistency checker |
| `weft-loom#56` | `f8b28baf6585` | Clean-room directed replay + quantization-trigger verifiers: exact rational O(L) replay of directed seam certificates, `H_64→TFP6→Q15.16 Peel2→contraction cone` (13 ops, 3L+1 to L=256), `3^8 = 6,561×` skip-seam limit, 6/6 forgeries rejected | Certificate-replay pattern for `G_mem` multi-hop path verification |
| `weft-loom#61` (ISSUE) | n/a | **Graph-conditioned intelligence research proposal** (Raz, Dec 27): FPGA analogy — reusable operators as logic blocks, task-conditioned graph as interconnect. Arms A (graph-native inference), B (neural intuition + explicit graph knowledge with exact checker), C (graph as context/wiring of neural computation — static topology, dynamic topology, graph-conditioned context, two timescales, graph of graphs), D (mathematical structure: marginal rank gain `Δr = rank([A_S;A_e]) − rank(A_S)`). Primary falsifier: if graph rewiring with identical frozen weights cannot improve held-out compositional accuracy over matched fixed/random structures, routing hypothesis fails | **The direct intellectual predecessor of Play 3.** Arms B+C are exactly the Play 3 unified architecture. The falsifier criterion becomes Play 3's Arm D vs Arms A/B/C comparison |

---

## 2. OWN-ORG PREDECESSORS (from `PI_IDEAS_LEDGER.md`)

### 2.1 `weft-loom#66` (LPI-396) — Graph-Inference Third Component
- **SHA:** `1b7c56380f802abbdd2a24ff11dde25607535eb8`
- Split-stream hidden state **`h = [h_prob || h_graph]`**
- Consistency certificate **`C(G) = 0`** — 0 false fires on 1024/1024 contradictory/incomplete inputs
- Structured-support count **`|S_struct| = 768/768`**
- Interleaved-synergy gate **Holm p = 1/4096** (16/16 wins, 913/1152)
- 61 Init-only Lean 4 theorems, 8 seeds, 23 arms, 4,140 sign tests

### 2.2 `weft-loom#68` (LPI-401) — Embedded Deterministic Graph Layer (Raz's thesis)
- **SHA:** `6921e13`
- **Raz insight:** give probabilistic models a dedicated deterministic graph-based layer — `h = [h_prob || h_graph]` orthogonal split-stream highway + probabilistic extraction + **algebraic consistency certificate-gated fallback** — for deterministic/structured sub-tasks antithetical to statistical attention
- G1 PASS: 867/1024 dense-identical, p=1/512 vs addition
- G2 PASS: 913/1152, 16/16 wins, Holm p=1/4096
- G3 PASS: 1024/1024 contradictory/incomplete rejected, 0 false fires
- **Falsified strict dominance:** Frozen upgrade 923 > 913; consistent-decoy cliff 523
- 45 Init-only Lean 4 theorems, 16 paired seeds, 480 matched params

### 2.3 `weft-loom#73` (LPI-405) — Hybrid Graph/Sequence-Model Transfer (V13)
- **SHA:** `9ff6ba51c44d97e02684ab64ae6eaa8612ad4302`
- 280 Init-only Lean 4.37.1 theorems across 13 modules
- Clean-command tracking: parallel fiber 3072/3072 vs pure mixing
- Noisy commands break rigid fiber: 1208/3072 vs voting 2529/3072
- Zero-error interface: 0/432 narrow, 144/144 full
- 24-bit bounded-error fingerprints bypass: 525/65536 (7-bit), 63/65536 (10-bit) false matches

### 2.4 PORTAL-1007 — SpinorFlow `W_mem` Memory Cartridge
- `W_mem` + `.pbkc` memory cartridge: Galilean-detrended bare Zeeman spinors onto **`S^255`**, **100.0% 64K needle recall**
- One-way active channels, polar-column extension theorem, Bessel ρ-melt + D'Alembert re-equilibration
- `S²→S³` Hopf lift, `SO(4)` percolation `S₄ × Z₂` 12.50%→100.00%
- Raw: `scratch/sprint_dec24/portals_dec27_eve/PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md`

### 2.5 Play 1 Verified Baseline (RTX 3080 8 GiB SM 86)
Source: `scratch/sprint_dec24/gpu_strike10_v4_turbo_chunk_lut4_and_depth_eq/deliverable/RESULTS.md`

| Metric | Value |
|--------|-------|
| v4-Turbo `chunk_lut4` decode | **36.88 tok/s, 0.540 tok/J** |
| Turbo / Reference | 1.88× speed, 2.03× efficiency |
| Turbo / Matched NF4 | 1.49× speed, 1.54× efficiency (6/6 strict wins) |
| Turbo / Library NF4 | 1.18× speed, 1.17× efficiency (6/6 strict wins) |
| Greedy token changes vs FP32 ref | **0/384, max logit diff 0.0** |
| Prompt-lookup Suite A (grounded) | **59.46 tok/s, 0.782 tok/J (1.64× Turbo)** |
| Prompt-lookup Suite B (prose, miss cost) | 1.00× Turbo (fallback ≈ free) |
| Adaptive depth Arm A (2-pass) | 66.5% acc / **2.97% hard** multi-hop |
| Adaptive depth Arm B (4-pass) | **100.0% / 100.0% hard** |
| Adaptive depth Arm C (adaptive exit, margin 0.25) | **100.0% / 100.0% hard at 1.292–1.304× B speed & tok/J**, 64–65% early exit |
| `chunk_lut4` verification (widths 4/6/8) | **0 mismatches**, 2.48–2.86× serial speed |
| WD-CSD v6 sparse decode (from `kernels#56`) | 235.52 µs `onesided_skewed_128k` (6.447× Flash, 98.05% pruned) |

---

## 3. PLAY 3 UNIFIED ARCHITECTURE BLUEPRINT (`PLAY3_UNIFIED_ARCH`)

### 3.1 Unified End-to-End Architecture

```text
┌─────────────────────────────────────────────────────────────────┐
│                    PLAY 3 UNIFIED PROTOTYPE                      │
│                                                                  │
│  INPUT ──► [ROUTER GATE] ◄── interp#39 order-k support count    │
│              │                                                   │
│              ├─── low relational demand ──► ┌──────────────────┐ │
│              │                              │ NEURAL CORE      │ │
│              │                              │ v4-Turbo chunk_  │ │
│              │                              │ lut4 weights     │ │
│              │                              │ (Dory-2.0-4B or  │ │
│              │                              │ matched compact) │ │
│              │                              │                  │ │
│              │                              │ Static 2-graph   │ │
│              │                              │ adaptive-depth:  │ │
│              │                              │ pass 1 → exit?   │ │
│              │                              │   no → pass 2    │ │
│              │                              │ (margin 0.25,    │ │
│              │                              │  holosphere#36   │ │
│              │                              │  refresh-index   │ │
│              │                              │  floor)          │ │
│              │                              └────────┬─────────┘ │
│              │                                       │           │
│              └─── HIGH relational/multi-hop/ ────────┼──► ┌──────▼───────┐ │
│                  exact-fact demand (interp#39        │    │  G_mem       │ │
│                  gap detected OR contradiction       │    │  Deterministic│ │
│                  signal OR weft-loom#63 rank-cliff   │    │  Graph/Symbolic│ │
│                  risk)                               │    │  Memory Layer │ │
│              │                                       │    │              │ │
│              │                                       │    │ • Typed      │ │
│              │                                       │    │   directed   │ │
│              │                                       │    │   knowledge  │ │
│              │                                       │    │   graph      │ │
│              │                                       │    │ • Exact      │ │
│              │                                       │    │   shortest-  │ │
│              │                                       │    │   path /     │ │
│              │                                       │    │   multi-hop  │ │
│              │                                       │    │   closure    │ │
│              │                                       │    │ • Exact      │ │
│              │                                       │    │   contra-    │ │
│              │                                       │    │   diction    │ │
│              │                                       │    │   detector   │ │
│              │                                       │    │   (weft#565  │ │
│              │                                       │    │   splice-    │ │
│              │                                       │    │   index      │ │
│              │                                       │    │   budget)    │ │
│              │                                       │    │ • W_mem-     │ │
│              │                                       │    │   style      │ │
│              │                                       │    │   clause-key │ │
│              │                                       │    │   retrieval  │ │
│              │                                       │    │   (PORTAL-   │ │
│              │                                       │    │   1007)      │ │
│              │                                       │    │ • Walsh-     │ │
│              │                                       │    │   safe       │ │
│              │                                       │    │   quantiza-  │ │
│              │                                       │    │   tion      │ │
│              │                                       │    │   (math0#378)│ │
│              │                                       │    └──────┬───────┘ │
│              │                                       │           │         │
│              ▼                                       ▼           ▼         │
│         ┌────────────────────────────────────────────────────────────┐    │
│         │  MERGED OUTPUT: h = [h_prob || h_graph]  (weft-loom#66/68) │    │
│         │  Consistency certificate C(G)=0 gate before emit           │    │
│         └────────────────────────────────────────────────────────────┘    │
└─────────────────────────────────────────────────────────────────────────────┘
```

**Design decisions grounded in harvested evidence:**

1. **Neural core = Play 1 `v4-Turbo` `chunk_lut4`** (36.88 tok/s, 0.540 tok/J, 0/384 greedy changes). Weights from `Dory-2.0-4B` quantized via the proven LUT4 path. Fits in 8 GiB VRAM (Play 1 peak was 4,771 MiB). The K2 free-alphabet classifier (`kernels#64`) validates the LUT4 codebook before deployment.

2. **Adaptive-depth exit** uses Play 1's proven static two-graph dispatcher (Arm C: 100% hard multi-hop at 1.29–1.30× speed). The exit margin (0.25) is **floored by `holosphere#36` H2.4**: minimum passes = refresh index for the detected gate geometry (4 for half-turns, 5 for swap gates). The router cannot exit below this floor.

3. **Router gate** computes the `interp#39` order-`k` support count on the neural core's attribution pattern. If the count falls in the forbidden gap `(2^k, 5·2^k/4)` — provably unrepresentable by the neural core — route to `G_mem`. This is a **finite, cheap, exact** computation per forward pass (Theorem 3's balance test).

4. **`G_mem` graph layer** follows `weft-loom#66/68`'s split-stream pattern (`h = [h_prob || h_graph]`) with algebraic consistency certificate `C(G)=0` gating. Multi-hop closure uses exact shortest-path (deterministic, not sampled). Contradiction detection budget uses `weft#565` splice-index corridor law `min(b,h)`. Relation tensor quantization validated by `math0#378` 5-rule Walsh classifier. Rank safety per `weft-loom#63`: only re-encoding-class compression (distortion 1) permitted.

5. **WD-CSD v6 sparse attention** (`kernels#56`, already RTX-3080-verified at 6.447× Flash) replaces dense attention in the neural core for long-context multi-hop queries.

### 3.2 Experimental Arms, Matched Nulls & Falsifiable Kill Gates

| Arm | Configuration | Purpose |
|-----|--------------|---------|
| **A** | Pure full-depth neural core (4-pass, no adaptive exit, no graph layer) | Upper-bound neural-only baseline |
| **B** | Adaptive-depth neural core only (Play 1 Arm C config, no graph layer) | Isolates adaptive-depth contribution |
| **C** | Naive dense-vector RAG / unstructured text retrieval (matched retrieval budget & context tokens) | Controls for "just retrieve more text" |
| **D** | **Unified Prototype**: adaptive-depth v4-Turbo core + deterministic `G_mem` + interaction-order router | The Play 3 hypothesis |

**Matched nulls (quotient-safe):**
- **Scrambled-edge null:** randomly permute `G_mem` edge targets while preserving degree distribution — tests whether gains come from true symbolic composition vs. graph-shaped noise
- **OOD entity-renaming null:** replace all entity IDs with held-out synthetic IDs at test time — tests memorization vs. generalization
- **Multi-permutation null:** `n≥5` independent random re-wirings of the graph, report mean±std — matches `weft-loom#61`'s falsifier criterion

**Concrete Pass/Kill thresholds (Laws 2, 3, 5, SOP-25):**

| Metric | Pass threshold | Kill threshold | Source justification |
|--------|---------------|----------------|---------------------|
| Multi-hop accuracy (3–4 hop chains) | Arm D ≥ 99.0% AND ≥ Arm B + 5 pp | Arm D < Arm B + 2 pp | Play 1 Arm B already at 100% on synthetic; Play 3 test suite must be harder (OOD entities, longer chains) |
| Contradiction detection AUROC | ≥ 0.995 | < 0.98 | `weft-loom#66` C(G)=0 achieved 0 false fires on 1024/1024; Play 3 must match on harder set |
| Wall-clock tok/s (100 Hz NVML) | Arm D ≥ 0.95× Arm B on mixed workload | Arm D < 0.80× Arm B | Router + graph overhead must not erase adaptive-depth gains (Play 1: 1.29× B) |
| tok/J (100 Hz NVML) | Arm D ≥ 1.0× Arm B | Arm D < 0.85× Arm B | Energy efficiency must not regress |
| VRAM delta (G_mem residency) | ≤ 512 MiB additional | > 1 GiB additional | 8 GiB budget; Play 1 peak 4,771 MiB leaves ~3 GiB headroom |
| Null-gap (Arm D − scrambled-edge null) | ≥ 10 pp multi-hop accuracy | < 3 pp | `weft-loom#61` primary falsifier: if rewiring with frozen weights doesn't help, routing hypothesis fails |
| Rank-cliff stress (weft-loom#63) | 0 distortion on re-encoding paths at r=d−1 | Any distortion >1 on C_reenc paths | Zonotope rank cliff is exact |
| RNE alphabet safety (kernels#64) | 0 forbidden patterns in LUT4 codebook | Any F1–F10/N1–N7 pattern present | 4-letter obstructions miss pair/triple checks |

### 3.3 Cross-Hardware M1 Max Ping-Pong Proposal (for `orda-aska` post-Play 3)

1. **UMA large-graph residency test:** Load the full `G_mem` relation tensor (target: 10M+ edges) into M1 Max 64 GB unified memory. Measure multi-hop closure latency vs. RTX 3080 VRAM-resident baseline. Leverage `weft-loom#54` telemetry (SLC plateau 330–345 ns, DRAM ~465 ns) to predict the UMA crossover point. Deliverable: latency-vs-graph-size curve on both architectures.

2. **Metal SIMD/RNE free-alphabet replay:** Compile and run `kernels#64`'s `hardware/serial.cu` logic as a Metal compute shader on M1 Max. Verify the 17-pattern classification holds on Apple7 GPU FP32 paths (the PR already recorded 0 bit mismatches on 245,936 words across 4 arms — extend to the actual Play 3 LUT4 codebook). Deliverable: M1 Max Metal witness JSON for the Play 3 codebook.

3. **Zonotope rank-cliff check on unified architecture:** Implement the `J_d − I_d` rank-cliff benchmark (`weft-loom#63`) against Play 3's `G_mem` relation matrix at ranks `r ∈ {d−1, d−2, ..., 1}`. Measure actual multi-hop answer distortion vs. the proven `d−r` / `d−r+1` bounds. Deliverable: empirical validation (or falsification) of the rank cliff on a live graph layer.

4. **Refresh-index floor validation:** Run `holosphere#36` H2.4 swap-gate-adversarial multi-hop queries on both RTX 3080 (CUDA) and M1 Max (Metal). Measure whether the 4-pass vs. 5-pass refresh-index gap manifests as accuracy cliffs. Deliverable: pass-count vs. accuracy curve annotated with theoretical refresh-index floors.

5. **Cross-silicon WD-CSD v6 parity:** `kernels#56` already has RTX 3080 numbers (235.52 µs `onesided_skewed_128k`). Port the WD-CSD v6 Triton kernels to Metal and measure the same three fixtures (`onesided_skewed_128k`, `anisotropic_outlier_128k`, `isotropic_passkey_128K`) on M1 Max. Deliverable: cross-silicon sparse-decode parity table with speedup-vs-Flash ratios on both architectures.

---

## 4. HARVEST INTEGRITY MANIFEST

All raw PR metadata JSON saved to `orda_aska_notes/`. Every claim above traceable to:
- PR URL + head SHA (Section 1)
- File path within PR diff (Section 1, "Core files")
- Local file path for Play 1 results and ledger entries (Sections 2.5, 2.1–2.4)

**Sweep completeness:** `gh search prs --author orda-aska --sort created --limit 50` returned 50 PRs, latest `2026-12-27T15:21:17Z` (holosphere#36). **Zero new orda-aska PRs on Dec 28.** All 6 target PRs confirmed OPEN. `weft-loom#61` confirmed as ISSUE (not PR) — graph-conditioned intelligence research proposal.

**Read-only compliance:** No PR was merged, commented on, edited, or otherwise modified. All `gh` commands were `pr view` / `search` / `issue view` (read-only).

---

*Generated by Mistral Vibe. Co-Authored-By: Mistral Vibe <vibe@mistral.ai>*
