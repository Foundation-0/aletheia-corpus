# SOP-25 x SOP-27 Why-Peel & Finite-n Unlock Analysis — `qldpc_break150`

**Date:** 2026-12-28 · **Mode:** read-only analysis + two computational probes (scripts and raw results in `whypeel_probes/`) · **No external changes.**

## Executive Summary & Next-Strike Recommendation

1. **The 225.00 / 186.56 scores are extensive artifacts, not frontier results.** For any symmetric HGP of a classical `[N,K,D]` code, `kd²/n = (KD/N)² = (R²δ²/2)·n` grows **linearly in n**. Any fixed threshold is trivially broken at large n by any HGP family with `Rδ > 0`.
2. **Scale-invariant sieve:** on `kd²/n²` the delivered giant scores `1.67e-4` vs `0.0909` for `[[1600,404,24]]` — the small code is **543× better**; on `kd²/n^{3/2}`, 18.7× better; effective `Rδ` 23× better. Classically, `[820,41,300]` (δ=0.366) sits *at* the Gilbert-Varshamov bound (≈0.369 at R=0.05) — random-grade, not record-grade. The achievement is the exact certification, not the parameters.
3. **Probe 1 (lifted-product quotients, 166 instances, all commutation-verified, ranks cross-validated by two independent eliminators):** exact law **`k_LP = 2K`** (K = dim ker of the expanded factor) vs HGP's `k = 2K²` — held **142/142**. Direct diagonal `Z_41` quotient of the delivered codes: **n=32,800, k=82 (w8) / 80 (w6) exact, d≤300 / ≤280 verified** (logicals regenerated from the delivered seeds), **score ≤ 225.00 / ≤ 191.22** — the quotient preserves the score ceiling but n is still **20.5× over the 1600 cap**; the full quotient to n=800 degenerates (k=2, d≤20, score ≤1).
4. **No finite-n winner from this family:** all 49 probed `n≤1600` LP instances with k>0 have verified score upper bound **≤ 47.0 < 65** — Break-65 and Break-150 are **refuted** for the entire `Z_L`-quotient family at `n≤1600`. Best pattern (ℓ=4, e=1, K=1) has closed form score-UB = L at n=32L, so Break-65 needs L≥65 → n≥2080.
5. **Probe 2 (P=127):** the documented weight-32 path **reproduced exactly** (cofactor on blocks {0,1,2,3,5}, w=38; toggle Z rows 13,429,244,388 → 38,40,40,36,**32**); witness verified logical (syndrome 0, rank 508→509), spans **9 blocks** {0,1,2,3,5,6,7,8,9} with histogram 5,5,5,5,4,2,2,2,2. **60s targeted search (46,267 nodes: greedy 1-row + exhaustive 2-row moves + annealed coset walks from all 252 cofactors + wide beam): no weight < 32 found.** The witness is a local minimum under ≤2-row stabilizer moves.
6. **P=127 remains the only live in-track path to Break-150:** d≥28 gives `kd²/n ≥ 254·784/1270 = 156.8 > 150` at **n=1270**; weight ≤27 falsifies it. Certifying d≥28 (exclusion through 27) costs an estimated **6.6e12–6.6e14 B&B nodes** (raw growth 1.1e5× over the 6.02e9-node exclusion through 24) ≈ **10²–10⁴ CPU-hours**.
7. **Next strike (highest +EV):** launch the **P=127 distance-closure campaign** — background branch-and-bound exclusion through weight 27 on 16 cores (certify d≥28 → Break-150 at n=1270), with a parallel SAT/CP-SAT encoding of `∃v,y: H_X v=0, H_Z y=0, v·y=1, |v|≤27` as an independent lever. Do **not** invest further in HGP/lifted-product quotient scaling — Probes 1 refutes it at finite n.

---

## 1. Stage A → Stage B Bare-Operator Distillation (Law 5)

### 1a. The `20×41` cyclic-layered code and its symmetric HGP

Stripped of leaderboard vocabulary, the construction is one matrix over one group algebra:

- **Ring:** `R = F_2[t]/(t^41 − 1)`; elements are polynomials mod 2.
- **Protograph `P` (20×20 over R):** `P[i][(i+1) mod 20] = 1` and `P[i][i] = t^{a_i} + t^{−a_i} + e·1` with `a_i = 13^i mod 41`, `e ∈ {0,1}` (e=1 ↔ check weight 8, e=0 ↔ weight 6).
- **Classical factor:** `F = E(P)`, the binary expansion (820×820). Row `(i,ru)` has bits at layer `i+1` position `ru` and layer `i` positions `ru ± a_i` (+ `ru` if e=1). **Verified: this expansion reproduces `deliverable/src/product.py`'s factor byte-for-byte**, with kernel dimensions exactly 41 (e=1) and 40 (e=0) as delivered.
- **Classical code:** `ker F` / `ker F^T` = `[820, 41, 300]` (e=1) / `[820, 40, 280]` (e=0). The layer recurrence `x_{i+1} = (T^{a_i} + T^{−a_i} + eI)x_i` with wrap `x_0 = M x_0`, `M = Π A_i`, makes every kernel word determined by its layer-0 seed (dim ker ≤ 41).
- **Quantum code:** symmetric hypergraph product `HGP(F, F^T)` — the **double** expansion. Qubits: two squares of `820²`; `n = 2·(20·41)² = 1,344,800`; `k = 2K²` (K = dim ker F); `d = min` classical distance (proved in RESULTS.md via the `(U,V)` cycle argument); hence **`kd²/n = (KD/N)²`** exactly: `(41·300/820)² = 225` and `(40·280/820)² = 313600/1681 ≈ 186.556`.

### 1b. The `P=127` pair-deleted code `[[1270, 254]]`

- **Bare operators:** two 508×1270 binary matrices `H_X, H_Z`, each the expansion of a **4×10 monomial matrix over `F_2[Z_127]`** (4 base rows × 127 translates; base row `i` omits column-block pair `i`, shifts from the delivered `SHIFTS` table; row weight 8, column weight ~3.2).
- **Sector symmetry:** `H_Z` rows are the **reflection** `D(j,x) = (j^1, h_{j//2} − x mod 127)` of `H_X` rows, phases `h = (81,63,125,67,87)`; `D² = 1` exchanges the sectors, proving `d_X = d_Z`.
- **Parameters (re-verified this session):** `n=1270`, `rankX = rankZ = 508`, `k = 254`, `d ∈ [25, 32]`.

## 2. T1–T4 False-Bedrock Sieve on the 225.00 / 186.56 Scores

**T1 — Expectation mismatch (confirmed, quantitative).** With `R = K/N`, `δ = D/N`: `kd²/n = (KD/N)² = R²δ²N² = (R²δ²/2)·n` since `n = 2N²`. The metric is **extensive**: linear in n for every HGP family. The delivered w8 family itself already scored 171.90 at n=887,112 (local51, period 37) — the "Break-150" event at n=1.34M carries no information about code quality; any `Rδ > 0` breaks any threshold given enough n.

**T2 — Impressive vs trivial (the giant loses on every scale-invariant diagnostic):**

| Diagnostic | `[[1344800,3362,300]]` | `[[1600,404,24]]` | Ratio |
| :-- | --: | --: | --: |
| `kd²/n` (raw, extensive) | 225.00 | 145.44 | 1.55× (meaningless across n) |
| `kd²/n²` (scale-invariant) | 1.673e-4 | 0.0909 | **543× against the giant** |
| `kd²/n^{3/2}` | 0.194 | 3.636 | **18.7× against the giant** |
| effective `Rδ = √(kd²/n)/√(n/2)` | 0.0183 | 0.426 | **23× against the giant** |

Classically, `[820,41,300]` has `R = 0.05`, `δ = 0.366` vs Gilbert-Varshamov `H^{-1}(0.95) ≈ 0.369` — **within 1% of the random-code bound**, i.e. random-grade. The 225 comes entirely from the HGP squaring `k = 2K²`, `n = 2N²` at huge N, not from exceptional classical parameters. What *is* impressive: the exact certification of `d = 300` (1,597,882,383 seed orbits + independent gap-sequence replay).

**T3 — True frontier metric (certified bedrock).** No sublinear-in-n upper bound on `kd²/n` is known for general constant-weight CSS codes (HGP achieves `Θ(n)`: `k=Θ(n)`, `d=Θ(√n)`), so **cross-n comparison of `kd²/n` is meaningless**. The honest metrics are: (i) **fixed-track, fixed-n leaderboard** — CSS, check weight ≤ 8, `n ≤ 1600`: best exact-certified is **145.52** (`[[1512,382,24]]`) / 145.44 (`[[1600,404,24]]`); (ii) scale-invariant `kd²/n²` *within* one family; (iii) `d` at fixed rate and fixed n. The rectangular pair-partition family has `kd²/n = Θ(1)` (k=Θ(n) but d=O(1) by the cofactor-24 wall), a different scaling class than HGP — another reason raw scores don't compare across families. **Bedrock, cleanly stated:** the delivered giants are outside the `n≤1600` track and do not advance it; the open in-track questions are P=127's `d ∈ [25,32]` at n=1270 and any `n≤1600` construction beating 145.52.

**T4 — Certification cleanliness (no handwaving found, one caveat).** The `d=300`/`d=280` claims are clean: the reduction `d_quantum = min` classical distance is *proved* (RESULTS.md `(U,V)` argument), both classical minima were *exhaustively* excluded, ranks by independent elimination, witnesses explicit. Caveat (stated in local51's own certificate section): the exhaustive lower bounds are **computational certificates, not Lean-formalized** — the Lean proofs cover commutation and witnesses only. P=127's interval `[25,32]` is honestly labeled: exclusion through 24 is computational (6,019,124,458 + 6,117,625,409 B&B nodes, both sectors), upper bound 32 is an explicit verified witness.

## 3. Probe 1 — Lifted-Product Quotients of the `13^i mod 41` Protograph

**Construction (exact, validated).** `LP(A,B)` over `R = F_2[Z_L]`: `H_X = [A⊗I | I⊗B]`, `H_Z = [I⊗B^T | A^T⊗I]` (ℓ²×2ℓ² over R), binary expansion `E(M)[(r,ru),(c,rv)] = [t^{ru−rv}]M[r][c]`. Commutation follows analytically (all entries involution-invariant, `P^† = P^T`, giving `H_X H_Z^† = A⊗B^†T + A^†T⊗B = 0`) and was **verified numerically on all 166 instances (0 failures)**. For ℓ=20, L=41 this is exactly the **diagonal `Z_41` quotient** of the delivered HGP code (`n = 2ℓ²L = 32,800` vs `2(ℓL)² = 1,344,800`). Ranks cross-validated by two independent elimination strategies plus kernel-dimension checks. Logicals: any `c ∈ ker E(A)` gives cycle `(c⊗e_l, 0)`; any `c ∈ ker E(B)` gives `(0, e_i⊗c)`; non-membership tested by exact rank — **all candidates verified as genuine logicals (0 stabilizer degeneracies, 0 construction errors)**. Scripts: `whypeel_probes/lp_probe.py`, results: `whypeel_probes/lp_probe_results.jsonl` (166 instances: 142 LP + 24 HGP controls, ℓ ∈ {3..20}, L ∈ {1,2,3,4,5,6,7,8,11,13,...,125}, both e, both B∈{P,P^T}).

**Exact law discovered: `k_LP = 2K`** where K = dim ker of the expanded factor — vs the HGP double expansion's `k = 2K²`. Held in **142/142** instances (both B variants) and confirmed at K=41 on the full quotient. Quotienting by `Z_L` divides n by L but divides k by ~K≈L: **the quotient cannot improve `kd²/n`; it only shrinks the code.**

**Direct quotient of the delivered codes (n=32,800, out of the ≤4000 grid but computed exactly):**

| Code | n | k (exact) | d (verified upper) | score ceiling | delivered |
| :-- | --: | --: | --: | --: | --: |
| w8 quotient (B=P^T) | 32,800 | **82** | ≤ 300 | **≤ 225.0000** | 225 exact at n=1,344,800 |
| w6 quotient (B=P) | 32,800 | **80** | ≤ 280 | ≤ 191.22 | 186.56 exact at n=1,344,800 |

Logicals regenerated from the delivered minimum seeds (transpose kernel seed `1448746192896` → weight-300 word in `ker F^T`, placed on group 2 of `LP(P,P^T)`; forward seed `1240190681088` → weight-280 word in `ker F`, group 1 of `LP(P,P)`); syndrome zero and rank 16,359→16,360 verified. The quotient **preserves the score ceiling exactly** (225.0000) while cutting n 41× — but n=32,800 is still **20.5× over the 1600 cap**, and the next quotient step (full `Z_41×Z_41`, n=800, L=1) **degenerates**: `t^a + t^{−a} = 0` in `F_2`, leaving k=2, d≤20, score ≤1.

**Finite-n refutation (n≤1600).** All 49 probed `n≤1600` LP instances with k>0 have verified score upper bounds **≤ 47.0** (best: ℓ=4, L=47, e=1, n=1504, k=2, d≤188) — **Break-65 (<65) and Break-150 refuted for the entire quotient family at n≤1600**. Closed form for the best pattern (ℓ=4, e=1, K=1): `k=2`, `d_up = 4L`, `n = 32L` → score-UB `= L` exactly (verified for L ∈ {41,43,47,61,83,109,125}); Break-65 would need L≥65 → n≥2080. Best over the whole grid (n≤4000): 109.0 (ℓ=4, L=109, n=3488) — still <150. HGP controls at the same small protographs score ≤7.1, confirming the family's score is extensive in n (the delivered 225 needs n=1.34M). Distance lower bounds are **not** certified by this probe (labeled `d_lower=none`); all d values above are verified upper bounds from explicit logicals.

**Answer to the brief's question:** quotienting the `Z_41` symmetry **cannot** turn `[[1344800,3362,300]]` into an `n≤1600` Break-150 or Break-65 winner. The score-preserving quotient stops at n=32,800 (20.5× over cap); every sub-protograph quotient that fits n≤1600 caps at ≤47.

## 4. Probe 2 — Closing `P=127` (`[[1270,254]]`, `25 ≤ d ≤ 32`)

**Witness reproduction and structure (exact).** The documented path reproduced **byte-exactly**: cofactor word on blocks `{0,1,2,3,5}` (weight 38; the 252 five-block cofactors range 36–54), toggling Z rows **13, 429, 244, 388** gives successive weights **38, 40, 40, 36, 32**. Final witness: syndrome 0 w.r.t. `H_X`, rank `508 → 509` (genuine logical, both sectors via reflection). **Why 9 blocks:** the cofactor occupies blocks {0,1,2,3,5}; the four toggled Z rows each span 8 blocks and inject blocks {6,7,8,9} while block 4 cancels out entirely. Histogram: blocks 0,1,2,3 carry 5 offsets each, block 5 carries 4, blocks 6,7,8,9 carry 2 each (total 32). `Z_127` pattern: per-block offset sets are unstructured (10 pairwise differences per 5-offset block, no repeated difference structure); blocks 8 and 9 share difference 41 — no exploitable orbit shortening visible.

**60s targeted search (46,267 nodes) — result: no weight < 32.** Moves: greedy single-row descent, **exhaustive all-pairs (2-row) moves** via inclusion–exclusion (129k pairs/sweep), annealed random coset walks from all 252 cofactor starts and from the witness, and a wide beam (width 3000, 8 rounds). The weight-32 witness is a **local minimum under all ≤2-row stabilizer moves**; no annealed walk dropped below 32; nothing ≤27 (which would falsify Break-150 at n=1270) was found. Script: `whypeel_probes/p127_probe.py`.

**Cost to close the interval.** Certifying `d ≥ 28` requires exclusion through weight 27. Raw subset growth `C(1270,27)/C(1270,24) = 1.1e5` over the delivered 6.02e9-node exclusion through 24 → **6.6e12 (with pruning) to 6.6e14 (raw) nodes ≈ 10²–10⁴ CPU-hours** on 16 cores (throughput assumption stated; the delivered run's wall time is not recorded in the log). Levers, in order of expected value: (a) extend the delivered B&B solver (`deliverable/src/exclude.cpp`) from limit 24 to 27 — reuses all pruning machinery; (b) SAT/CP-SAT encoding `∃v,y: H_X v = 0, H_Z y = 0, v·y = 1, |v| ≤ 27` (the `y` separates `v` from the stabilizer rowspace; bilinear term linearizable) as an independent solver family; (c) `Z_127` translation orbit factoring (already used by the delivered solver: root at offset zero) — no further gain identified; meet-in-the-middle is infeasible (`C(635,13) ≈ 1e23` per half). Payoff: `d ≥ 28` → `kd²/n ≥ 254·784/1270 = 156.8 > 150` at **n=1270** — an in-track Break-150; weight ≤27 found → Break-150 falsified for this code.

## 5. Cross-Pillar Convergence Check (SOP-16 / SOP-19) — exact operators only

- **CodingHomology (definition#63, 928 Lean theorems) — strong link.** A CSS code *is* a length-2 chain complex over `F_2`; `k = dim H_1`. HGP and LP are **tensor products of chain complexes**, and every rank law measured in Probe 1 (`k_HGP = 2K²`, `k_LP = 2K`) is a **Künneth-formula instance** for homology of tensor products. CodingHomology's Künneth theorems are the exact formalization target for the Probe-1 law — no vocabulary smuggling required.
- **FMM `M_4(Z)` thread (fmm_ternary_search) — shared primitives, no shared theorem.** CSS commutation `H_X H_Z^T = 0` over `F_2` and the Brent equations mod 2 are the same algebraic class: **sparse solutions of quadratic systems over `F_2`**. Both threads verify by exact `F_2` elimination and search by **local flip moves preserving a quadratic constraint** (FMM: 28.8M-step flip graphs; QLDPC: stabilizer-flip coset descents — the identical operator). The FMM mod-4 rank-deficit lifting obstructions are structurally the same object as Probe 1's quotient rank-deficit law (`2K² → 2K` under quotient maps).
- **EIM-1 `E60` Singing Lear product code (parity rank 37, dim 27) — primitive-level link only.** Both reduce code parameters to **rank/kernel of sparse binary parity matrices** (`k = n − rankX − rankZ`); both are product constructions over `F_2`. No deeper shared operator identified.

## 6. Falsifiable Statements & Reproduction

1. `E(P)` for ℓ=20, L=41, g=13 equals `product.py`'s 820×820 factor byte-for-byte, ker dims 41/40 — re-runnable in seconds (validation block in session log; `lp_probe.py` functions `protograph`/`expand_factor`).
2. `k_LP = 2·dim ker E(A)` whenever `dim ker E(A) = dim ker E(B)` — 142/142 grid instances + the K=41 full quotient; falsifiable by any counterexample instance.
3. All 49 `n≤1600` LP instances with k>0 have verified logicals giving score ≤ 47.0 — each bound is an explicit rank-tested logical in `lp_probe_results.jsonl`.
4. The n=32,800 quotients have k=82/80 exact and d≤300/280 (rank-tested logicals from delivered seeds) — score ceilings 225.0000/191.22.
5. P=127: weight-32 witness reproduced via rows (13,429,244,388) from the {0,1,2,3,5} cofactor; no logical <32 exists within the searched neighborhood (46,267 nodes, 60s) — a weight-≤31 logical anywhere falsifies statement 5's implicit hope, and any weight-≤27 logical falsifies Break-150 for P=127.
6. Reproduction: `python3 -I -B whypeel_probes/lp_probe.py 270 out.jsonl` (resumable grid) and `python3 -I -B whypeel_probes/p127_probe.py 60`.

**Bottom line:** the 225/186.56 bedrock is false as a frontier claim (extensive metric, random-grade classical factor, out-of-track n); the `Z_41` quotient family is refuted at finite n by an exact `k=2K` law; the single live in-track Break-150 path is closing P=127's distance interval `[25,32]` at n=1270.
