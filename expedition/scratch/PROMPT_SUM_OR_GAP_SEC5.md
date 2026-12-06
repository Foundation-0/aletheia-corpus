# Task: Complete Section 5 of `SumOrGap.lean` (`SumCircuit`, Cylinder-Cut Lower Bound, 3-Layer DAG Upper Bound, & Find et al. Q1 Disproof)

## Context
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean/SumOrGap.lean` ALREADY compiles cleanly with `0` warnings, `leanchecker --fresh RC=0`, and ZERO `Classical.choice` across Sections 1–4 (~2,360 lines), proving:
- **Section 1:** `Mat`, `b2n`, `natEqb`, `sumFin`, `matWeight`, `idMat`, `pairIdx`/`fstIdx`/`sndIdx`, `kron`, `IsK22Free`, `Rect`, `IsRectPartition`, `HasSumRankLe`, `rectPWeight`, `rectQWeight`, `hasSumRankLe_mono`, `rank_sum_id_kron_upper`, `rank_sum_id_kron_lower`.
- **Section 2:** Universal fraction-free integer elimination (`exists_nonzero_right_ker`, `left_ker_trivial_of_right_ker_trivial`), `watsonB`, `watsonT`, `watsonB_weight (= 15)`, `watsonBB_weight (= 225)`, `watsonT_left4_det (= 2)`, `watsonT_k22_free`, `watsonB_no_4_partition`, `watsonB_rank_sum_ge_5`, `watsonB_rank_sum_le_5`.
- **Section 3:** Clean-room 24-rectangle disjoint partition `watsonBB_rects24` (`watsonBB_partition24`, `watsonBB_P_weight = 89`, `watsonBB_Q_weight = 65`, `watsonBB_PQ_sum = 154`, `watsonBB_rank_sum_le_24`).
- **Section 4:** Constructive `NatPrime`, `prime_2`/`3`/`5`/`7`/`prime_157`, `extGcdAux`, `prime_dvd_mul_int`, `modInv_mul`, `pg2Size`, `pg2Mat`, `pg2Mat_symm`, `pg2Mat_k22_free`, `pg2Mat_col_weight (= p + 1)`, `pg2Mat_row_weight (= p + 1)`, `pg2Mat_weight (= (p + 1) * pg2Size p)`, `pg2Size_157 (= 24807)`, `pg2Weight_157 (= 3919506)`.

## What You Own
Extend ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean/SumOrGap.lean` by appending **Section 5** before `end SumOrGap`, and write a concise <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SUMORGAP_WORKER_RECEIPT.md`.
Do NOT modify Sections 1–4 of `SumOrGap.lean`, and do NOT touch `UlasStern18.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, or any Python verifier.

## CRITICAL Lean `4.36.0` Pure-`Init` Hygiene Rules (ZERO TOLERANCE)
1. **Zero imports** (Pure-`Init` Lean `4.36.0` ONLY), **zero `sorry`**, **zero `axiom`**, **zero `native_decide`**, **zero `Classical.choice`**, **zero warnings**.
2. **CRITICAL:** NEVER use `==`, `BEq.rfl`, or `beq_iff_eq` on `Nat`/`Fin` — in Lean `4.36.0` `instLawfulBEqNat` depends on `Classical.choice`! Always use `natEqb`, `natEqb_self`, `natEqb_false_of_ne`, or `if a = b then ... else ...`!
3. Use `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right` (NOT deprecated `if_pos`/`if_neg`/`dif_pos`/`dif_neg`) to avoid warnings.
4. Every new theorem's `#print axioms` MUST be a subset of `{propext, Quot.sound}` (ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`).
5. Must pass `lake build SumOrGap` (`RC=0`, `0` warnings) AND `LEAN_PATH=.lake/build/lib/lean leanchecker --fresh SumOrGap` (`RC=0`).

## Exact Section 5 Specification (`namespace SumOrGap`)

### 5.1 `SUM`-Circuit Model (Acyclic Unambiguous DAG)
- `structure SumCircuit (m n : Nat)` with fields:
  - `numInternal : Nat`
  - `edges : List (Nat × Nat)`
  - `valid : ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n + numInternal + m ∧ n ≤ e.2 ∧ e.1 < n + numInternal`
- `def SumCircuit.totalNodes {m n : Nat} (C : SumCircuit m n) : Nat := n + C.numInternal + m`
- `def SumCircuit.wires {m n : Nat} (C : SumCircuit m n) : Nat := C.edges.length`
- `def SumCircuit.inNode {m n : Nat} (_C : SumCircuit m n) (j : Fin n) : Nat := j.val`
- `def SumCircuit.outNode {m n : Nat} (C : SumCircuit m n) (i : Fin m) : Nat := n + C.numInternal + i.val`
- Define exact path count `pathCountAux (edges : List (Nat × Nat)) (fuel u v : Nat) : Nat` by structural recursion on `fuel`:
  - `| 0 => if u = v then 1 else 0`
  - `| f + 1 => (if u = v then 1 else 0) + (edges.filter (fun e => natEqb e.1 u)).foldl (fun acc e => acc + pathCountAux edges f e.2 v) 0` (or clean recursive `listSum (edges.map (fun e => if e.1 = u then pathCountAux edges f e.2 v else 0))` — structural recursion on `fuel` guarantees ZERO `WellFounded`/`Classical.choice` overhead!).
  - `def pathCount {m n : Nat} (C : SumCircuit m n) (u v : Nat) : Nat := pathCountAux C.edges (C.totalNodes - u) u v`
  - Prove the clean unfolding equation: for `u < C.totalNodes`,
    `pathCount C u v = (if u = v then 1 else 0) + listSum (C.edges.map (fun e => if e.1 = u then pathCount C e.2 v else 0))`
    (using fuel invariance: for any `f ≥ C.totalNodes - u`, `pathCountAux C.edges f u v = pathCountAux C.edges (C.totalNodes - u) u v` because every outgoing edge `(u, w) ∈ C.edges` satisfies `u < w < C.totalNodes`, hence `C.totalNodes - w < C.totalNodes - u`!).
  - Prove basic properties:
    - `pathCount_out_sink`: for any output `i : Fin m`, `pathCount C (C.outNode i) v = if C.outNode i = v then 1 else 0` (since no edge starts at `≥ n + C.numInternal`).
    - `pathCount_ge_mul`: for all `u w v < C.totalNodes`, `pathCount C u w * pathCount C w v ≤ pathCount C u v` (easy induction on `C.totalNodes - u`).
    - `pathCount_ge_edge`: if `(u, w) ∈ C.edges`, then `pathCount C w v ≤ pathCount C u v` and `pathCount C s u * pathCount C w t ≤ pathCount C s t`.
- `def ComputesSum {m n : Nat} (C : SumCircuit m n) (M : Mat m n) : Prop := ∀ (i : Fin m) (j : Fin n), pathCount C (C.inNode j) (C.outNode i) = b2n (M i j)`

### 5.2 Cylinder-Cut Lower Bound (Constructive!)
Prove:
```lean
theorem cylinder_cut_lower_bound {m n N r : Nat}
    (B : Mat m n) (H : Mat N N)
    (hB : ∀ k < r, ¬ HasSumRankLe B k)
    (hK22 : IsK22Free H)
    (hCol : ∀ j : Fin N, 2 ≤ sumFin (fun i => b2n (H i j)))
    (C : SumCircuit (m * N) (n * N))
    (hC : ComputesSum C (kron B H)) :
    r * matWeight H ≤ C.wires
```
Clean proof blueprint:
- For any node `w : Nat`:
  - `reachesOut C w (a : Fin m) (x : Fin N) : Bool := decide (0 < pathCount C w (C.outNode (pairIdx a x)))`
  - `reachedFromIn C w (c : Fin n) (y : Fin N) : Bool := decide (0 < pathCount C (C.inNode (pairIdx c y)) w)`
  - `outBlock C w (x : Fin N) : Bool := decide (∃ a : Fin m, reachesOut C w a x = true)`
  - `inBlock C w (y : Fin N) : Bool := decide (∃ c : Fin n, reachedFromIn C w c y = true)`
  - `outCard C w : Nat := sumFin (fun x : Fin N => b2n (outBlock C w x))`
  - `inCard C w : Nat := sumFin (fun y : Fin N => b2n (inBlock C w y))`
- Key lemmas:
  1. `reaches_sound`: `reachedFromIn C w c y = true → reachesOut C w a x = true → B a c = true ∧ H x y = true` (by `pathCount_ge_mul` and `hC`).
  2. `k22_dichotomy`: `2 ≤ outCard C w → inCard C w ≤ 1` (by `exists_two_true_of_sumFin_ge_2` + `hK22`).
  3. `outBlock_mono`: `(u, v) ∈ C.edges → outBlock C v x = true → outBlock C u x = true`, hence `outCard C v ≤ outCard C u`.
  4. `inNode_high_of_B`: if `B a c = true`, then `2 ≤ outCard C (C.inNode (pairIdx c y))` (since `H x' y = true → reachesOut C (inNode (c,y)) a x' = true`, so `outCard ≥ colWeight H y ≥ 2`).
  5. `outNode_card_eq_one`: `outCard C (C.outNode (pairIdx a x)) = 1` (unique `x` since outputs are sinks!).
  6. Define `isCutEdge C (e : Nat × Nat) : Bool := decide (2 ≤ outCard C e.1 ∧ outCard C e.2 = 1 ∧ inCard C e.1 = 1)` and for fixed `(x, y) : Fin N × Fin N`, `isCutEdgeFor C x y (e : Nat × Nat) : Bool := isCutEdge C e && outBlock C e.2 x && inBlock C e.1 y`.
  7. Prove the exact path-cut identity: define `pathCountHigh C u w` (same as `pathCount` restricting intermediate steps to `2 ≤ outCard C z`) and show:
     - Since `outCard` is non-increasing along edges, if `2 ≤ outCard C w`, then `pathCountHigh C u w = pathCount C u w`!
     - For any `u` with `2 ≤ outCard C u` and any `(a, x)`, by induction on `C.totalNodes - u`:
       `pathCount C u (C.outNode (pairIdx a x)) = listSum (C.edges.map (fun e => if 2 ≤ outCard C e.1 ∧ outCard C e.2 = 1 then pathCountHigh C u e.1 * pathCount C e.2 (C.outNode (pairIdx a x)) else 0))`!
  8. Specialize to `u = C.inNode (pairIdx c y)` for any `(x, y)` with `H x y = true`:
     - Show for EVERY `(a, c) : Fin m × Fin n`:
       `b2n (B a c) = listSum ((C.edges.filter (isCutEdgeFor C x y)).map (fun e => b2n (reachesOut C e.2 a x && reachedFromIn C e.1 c y)))`!
     - Converting the filtered list `L := C.edges.filter (isCutEdgeFor C x y)` to `Fin L.length → Rect m n` gives `HasSumRankLe B L.length`, hence `r ≤ (C.edges.filter (isCutEdgeFor C x y)).length`!
  9. Since every `e ∈ C.edges` with `isCutEdge C e = true` has `outCard C e.2 = 1` and `inCard C e.1 = 1`, `isCutEdgeFor C x y e = true` holds for AT MOST ONE `(x, y) : Fin N × Fin N`!
  10. Therefore `sumFin (fun x => sumFin (fun y => if H x y then (C.edges.filter (isCutEdgeFor C x y)).length else 0)) ≤ C.edges.length = C.wires`, and since each `H x y = true` contributes `≥ r`, `r * matWeight H ≤ C.wires`!!

### 5.3 Constructive 3-Layer DAG, Reassociation, & Block-Diagonal Upper Bounds
1. Construct `threeLayerDAG {mA nA r N : Nat} (rects : Fin r → Rect mA nA) (H : Mat N N) : SumCircuit (mA * N) (nA * N)` (explicit 4-layer DAG: inputs `nA * N`, L1 `r * N`, L2 `r * N`, outputs `mA * N`, total internal `2 * r * N`; edges generated deterministically via `finRange` / recursion on `Nat`) and prove:
   - `theorem threeLayerDAG_wires : (threeLayerDAG rects H).wires = r * matWeight H + (rectPWeight rects + rectQWeight rects) * N`
   - `theorem threeLayerDAG_computes (hpart : IsRectPartition A r rects) : ComputesSum (threeLayerDAG rects H) (kron A H)`
2. Construct `reindexCircuit` (explicit bijection on input/output `Fin` indices preserving `wires` and `ComputesSum`) so:
   - `kron (kron B B) H` immediately yields a `SumCircuit (5 * (5 * N)) (5 * (5 * N))` computing `kron B (kron B H)` with the EXACT same `wires`!
3. Construct `blockDiagCircuit {m n : Nat} (N : Nat) (C : SumCircuit m n) : SumCircuit (N * m) (N * n)` (disjoint union of `N` copies of `C`), proving:
   - `theorem blockDiagCircuit_wires : (blockDiagCircuit N C).wires = N * C.wires`
   - `theorem blockDiagCircuit_computes (hC : ComputesSum C M) : ComputesSum (blockDiagCircuit N C) (kron (idMat N) M)`
   And via `reindexCircuit`, `kron (idMat N) (kron (kron B B) H)` immediately yields a `SumCircuit ((N * 5) * (5 * N)) ((N * 5) * (5 * N))` computing `kron (kron (idMat N) B) (kron B H)` with the EXACT same `wires`!

### 5.4 Main Disproof Theorems of Find et al. (`arXiv:1304.0513`) Q1
Prove ALL of:
1. `theorem find_q1_unequal_lower_bound (q : Nat) (hq : NatPrime q) (C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q)) (hCA : ComputesSum C_A (kron watsonB (pg2Mat q))) : 25 * (q + 1) * pg2Size q ≤ 5 * C_A.wires`
2. `theorem find_q1_unequal_disproof (q : Nat) (hq : NatPrime q) (hq154 : 154 ≤ q) : ∃ C_BA : SumCircuit (5 * (5 * pg2Size q)) (5 * (5 * pg2Size q)), ComputesSum C_BA (kron watsonB (kron watsonB (pg2Mat q))) ∧ C_BA.wires = (24 * (q + 1) + 154) * pg2Size q ∧ ∀ C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q), ComputesSum C_A (kron watsonB (pg2Mat q)) → C_BA.wires + (q - 153) * pg2Size q ≤ 5 * C_A.wires ∧ C_BA.wires < 5 * C_A.wires`
3. `theorem find_q1_equal_size_disproof (q : Nat) (hq : NatPrime q) (hq154 : 154 ≤ q) : (∀ k < 5 * pg2Size q, ¬ HasSumRankLe (kron (idMat (pg2Size q)) watsonB) k) ∧ HasSumRankLe (kron (idMat (pg2Size q)) watsonB) (5 * pg2Size q) ∧ ∃ C_eq : SumCircuit ((pg2Size q * 5) * (5 * pg2Size q)) ((pg2Size q * 5) * (5 * pg2Size q)), ComputesSum C_eq (kron (kron (idMat (pg2Size q)) watsonB) (kron watsonB (pg2Mat q))) ∧ C_eq.wires = (24 * (q + 1) + 154) * pg2Size q * pg2Size q ∧ ∀ C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q), ComputesSum C_A (kron watsonB (pg2Mat q)) → C_eq.wires + (q - 153) * pg2Size q * pg2Size q ≤ (5 * pg2Size q) * C_A.wires ∧ C_eq.wires < (5 * pg2Size q) * C_A.wires`
4. Concrete Certified `q = 157` Instantiations (invoking `prime_157` — ZERO external oracles!):
   - `theorem find_q1_q157_unequal_certified`: `C_BA.wires = 97888422`, `C_BA.wires < 97962843`, and `∀ C_A, ComputesSum C_A (kron watsonB (pg2Mat 157)) → 97987650 ≤ 5 * C_A.wires ∧ C_BA.wires + 99228 ≤ 5 * C_A.wires ∧ C_BA.wires + 24807 < 5 * C_A.wires`
   - `theorem find_q1_q157_equal_certified`: `rank_SUM(I_24807 ⊗ watsonB) = 124035`, `C_eq.wires = 2428318084554`, `C_eq.wires < 2430164246301`, and `∀ C_A, ComputesSum C_A (kron watsonB (pg2Mat 157)) → 2430779633550 ≤ 124035 * C_A.wires ∧ C_eq.wires + 2461548996 ≤ 124035 * C_A.wires ∧ C_eq.wires + 615387249 < 124035 * C_A.wires`
5. Sharpness & Asymptotic Squeeze:
   - `theorem crossover_sharp_154 : (24 * (153 + 1) + 154 = 25 * (153 + 1)) ∧ (24 * (154 + 1) + 154 < 25 * (154 + 1))`
   - `theorem crossover_sharp_157 : (24 * (156 + 1) + 157 = 25 * (156 + 1)) ∧ (24 * (157 + 1) + 157 < 25 * (157 + 1))`
   - `theorem asymptotic_squeeze_24_25 (q : Nat) : 25 * (24 * (q + 1) + 154) = 24 * (25 * (q + 1)) + 3850`

## Verification Before Finishing
1. Run `lake build SumOrGap` (`RC=0`, `0` warnings).
2. Run `LEAN_PATH=.lake/build/lib/lean leanchecker --fresh SumOrGap` (`RC=0`).
3. Run a `lean --stdin` `#print axioms` check on ALL Section 5 theorems confirming ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SUMORGAP_WORKER_RECEIPT.md`.
