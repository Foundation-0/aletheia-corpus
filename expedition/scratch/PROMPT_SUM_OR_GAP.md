# Task: Clean-Room Pure-`Init` Lean `4.36.0` Formalization of `SumOrGap.lean` (Find et al. `arXiv:1304.0513` Q1 Disproof)

## Target File & Workspace
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean`
- Create ONLY: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/dec05-sum-or-gap-lean/SumOrGap.lean`
- Write a concise <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SUMORGAP_WORKER_RECEIPT.md`.
- Do NOT touch `UlasStern18.lean` (another worker owns it!), `lakefile.toml`, `lean-toolchain`, or `lake-manifest.json`.
- Do NOT access external repositories or the internet; everything is 100% self-contained clean-room below.

## Hard Formal Hygiene Constraints (ZERO TOLERANCE)
1. **Pure-`Init` Lean `4.36.0` ONLY:** Zero `import` statements (no Mathlib, no Std, no external packages).
2. **Zero `sorry`, zero `axiom`, zero `native_decide`, zero `Classical.choice`, zero `unsafe`/`implemented_by`/`extern`, zero compiler warnings.**
3. Every theorem's `#print axioms` MUST be a subset of `{propext, Quot.sound}` (prefer empty `[]` or `[propext]`; ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`).
4. Must pass:
   - `lake build SumOrGap` (`RC=0`, `0` warnings)
   - `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh SumOrGap` (`RC=0`)

## Complete Mathematical Specification (`namespace SumOrGap`)

### 1. Boolean Matrices, Kronecker Products & Disjoint Rectangle Partitions (`rank_SUM`)
- `abbrev Mat (m n : Nat) := Fin m → Fin n → Bool`
- `def b2n (b : Bool) : Nat := if b then 1 else 0`
- `def sumFin {k : Nat} (f : Fin k → Nat) : Nat` (clean structural helper over `Fin k`, prove `sumFin_add`, `sumFin_le`, `sumFin_mul_left`, `sumFin_comm`, `sumFin_eq_zero_iff`, `sumFin_pos_of_mem`, etc. without `Classical.choice`!).
- `def matWeight {m n : Nat} (M : Mat m n) : Nat := sumFin (fun i => sumFin (fun j => b2n (M i j)))`
- `def idMat (N : Nat) : Mat N N := fun i j => i.val == j.val`
- `def kron {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2) : Mat (m1 * m2) (n1 * n2)` defined cleanly via `div`/`mod` (with index helpers `pairIdx (i1 : Fin m1) (i2 : Fin m2) : Fin (m1 * m2)` and `fstIdx`/`sndIdx` satisfying exact round-trip lemmas!).
- `def IsK22Free {m n : Nat} (M : Mat m n) : Prop := ∀ (i1 i2 : Fin m) (j1 j2 : Fin n), i1 ≠ i2 → j1 ≠ j2 → M i1 j1 = true → M i1 j2 = true → M i2 j1 = true → M i2 j2 = true → False`
- `abbrev Rect (m n : Nat) := (Fin m → Bool) × (Fin n → Bool)`
- `def IsRectPartition {m n : Nat} (M : Mat m n) (k : Nat) (rects : Fin k → Rect m n) : Prop := ∀ (i : Fin m) (j : Fin n), sumFin (fun r => b2n ((rects r).1 i && (rects r).2 j)) = b2n (M i j)`
- `def HasSumRankLe {m n : Nat} (M : Mat m n) (k : Nat) : Prop := ∃ rects : Fin k → Rect m n, IsRectPartition M k rects`
- `def rectPWeight {m n k : Nat} (rects : Fin k → Rect m n) : Nat := sumFin (fun r => sumFin (fun i => b2n ((rects r).1 i)))`
- `def rectQWeight {m n k : Nat} (rects : Fin k → Rect m n) : Nat := sumFin (fun r => sumFin (fun j => b2n ((rects r).2 j)))`
- Prove `hasSumRankLe_mono : k1 ≤ k2 → HasSumRankLe M k1 → HasSumRankLe M k2` (pad with empty rects `(fun _ => false, fun _ => false)`).
- Prove **block-diagonal rank additivity**:
  - `theorem rank_sum_id_kron_lower {m n N r : Nat} (B : Mat m n) (hB : ∀ k < r, ¬ HasSumRankLe B k) : ∀ k < N * r, ¬ HasSumRankLe (kron (idMat N) B) k`
    (Proof: any rectangle touching row `(b1, i1)` and col `(b2, j2)` with `b1 ≠ b2` would cover a `0` entry of `idMat N ⊗ B`, impossible! So every nonempty rectangle is supported in a single diagonal block `b : Fin N`, partitioning the `k` rectangles across the `N` blocks, and each block `b` needs `≥ r` rectangles, hence `k ≥ N * r`!)
  - `theorem rank_sum_id_kron_upper {m n N r : Nat} (B : Mat m n) (hB : HasSumRankLe B r) : HasSumRankLe (kron (idMat N) B) (N * r)`

### 2. Watson's `5 × 5` Matrix `watsonB` & Algebraic Proof that `rank_SUM(watsonB) = 5`
Define `watsonB : Mat 5 5` (top `4 × 5` submatrix `watsonT` is vertex-edge incidence of `K_4 \ {23}` ordered so `det(T[:,:4]) = +2`, row 4 is all-ones):
- Row 0: `[1, 0, 1, 1, 0]` (cols `{0, 2, 3}`)
- Row 1: `[1, 1, 0, 0, 1]` (cols `{0, 1, 4}`)
- Row 2: `[0, 1, 1, 0, 0]` (cols `{1, 2}`)
- Row 3: `[0, 0, 0, 1, 1]` (cols `{3, 4}`)
- Row 4: `[1, 1, 1, 1, 1]` (cols `{0, 1, 2, 3, 4}`)

Prove:
- `theorem watsonB_weight : matWeight watsonB = 15`
- `theorem watsonBB_weight : matWeight (kron watsonB watsonB) = 225`
- `theorem watsonT_k22_free : IsK22Free watsonT`
- `theorem watsonT_left4_det : det4 watsonT_left4 = 2` (exact integer 4×4 determinant!)
- `theorem watsonB_row_sum_eq_two_row4 : ∀ j : Fin 5, sumFin (fun i : Fin 4 => b2n (watsonB ⟨i.val, by omega⟩ j)) = 2 * b2n (watsonB ⟨4, by omega⟩ j)` (explaining why `rank_R(B) = rank_+(B) = 4`).
- `theorem watsonB_no_4_partition : ¬ HasSumRankLe watsonB 4`
  **Clean pure-algebraic proof (ZERO brute force, ZERO `native_decide`, runs in milliseconds!):**
  Given `IsRectPartition watsonB 4 rects`, let `P (i : Fin 5) (r : Fin 4) : Int := b2n ((rects r).1 i)` and `Q (j : Fin 5) (r : Fin 4) : Int := b2n ((rects r).2 j)`.
  Let `A := watsonT_left4` (4×4 `Int` matrix with `det = 2`) and define its explicit `4 × 4` integer adjugate matrix `adjA` (so `A * adjA = 2 * I_4` and `adjA * A = 2 * I_4`, checked by `decide` / `rfl`!).
  Let `Ptop` (`4 × 4` top rows of `P`) and `QleftT` (`4 × 4` transpose of top 4 rows of `Q`), so `Ptop * QleftT = A`.
  1. Then `Ptop * (QleftT * adjA) = 2 * I_4`.
  2. Prove the elementary 4×4 integer matrix lemma: for any 4×4 `Int` matrices `X, Y`, if `X * Y = 2 * I_4`, then `Y * X = 2 * I_4`! (Proof: using explicit 4×4 `det4` + `adj4` identities `adj4 X * X = det4 X * I_4` and `det4 (X * Y) = det4 X * det4 Y` — wait, even simpler! Just prove `det4_mul` or note that `X` is a `{0,1}` 4×4 matrix? Even faster: `Ptop` is a `Bool` 4×4 matrix (`Fin 4 → Fin 4 → Bool`) — or prove `adj4 X * X = det4 X * I_4` directly for arbitrary `4×4 Int` matrices via ring/omega, then `det4 X * (Y * X) = (adj4 X * X) * (Y * X) ...` wait: `adj4 X * (X * Y) = adj4 X * (2 * I_4) => (det4 X) * Y = 2 * adj4 X`, so `(det4 X) * (Y * X) = 2 * (adj4 X * X) = 2 * (det4 X) * I_4`, and since `det4 X * det4 Y = det4 (2 * I_4) = 16 ≠ 0`, `det4 X ≠ 0`, cancel `det4 X` over `Int` to get `Y * X = 2 * I_4`!! Completely general and takes ~30 lines!).
  3. Therefore `QleftT * (adjA * Ptop) = 2 * I_4`!
  4. Define the row vector `w (r : Fin 4) : Int := (∑_{i < 4} P i r) - 2 * P 4 r`.
     Using `watsonB_row_sum_eq_two_row4` on `j < 4`, we get `(w * QleftT) j = 0` for all `j : Fin 4`!
  5. Multiply on the right by `adjA * Ptop`: `2 * w r = 0`, so `w r = 0`, i.e., `∑_{i < 4} P i r = 2 * P 4 r` for EVERY `r : Fin 4`!
  6. Could any column `r` of `Ptop` be all-zero? No, because `(QleftT * adjA) * Ptop = 2 * I_4` implies the `(r, r)` entry is `2 ≠ 0`!
  7. Since `P i r ∈ {0, 1}` and `∑_{i < 4} P i r ≥ 1` and equals `2 * P 4 r`, we MUST have `P 4 r = 1` AND `∑_{i < 4} P i r = 2` for EVERY `r : Fin 4`!
  8. Thus each rectangle `r` contains 2 distinct rows `i1 ≠ i2` of `watsonT`. By `watsonT_k22_free`, it can contain AT MOST 1 column (`∑_{j < 5} Q j r ≤ 1`)!
  9. Summing over `r : Fin 4`: `5 = ∑_{j < 5} watsonB 4 j = ∑_{r < 4} P 4 r * (∑_{j < 5} Q j r) ≤ 4`, CONTRADICTION!
- Deduce `theorem watsonB_rank_sum_ge_5 : ∀ k < 5, ¬ HasSumRankLe watsonB k` and `theorem watsonB_rank_sum_le_5 : HasSumRankLe watsonB 5`!

### 3. Clean-Room 24-Rectangle Disjoint Partition of `watsonB ⊗ watsonB` (`|P| = 89, |Q| = 65, |P| + |Q| = 154`)
Encode this EXACT clean-room verified 24-rectangle partition (`watsonBB_rects24 : Fin 24 → Rect 25 25`, verified `P @ Q^T = watsonB ⊗ watsonB`, `|P| = 89`, `|Q| = 65`, `|P| + |Q| = 154`):
- `0`:  R=`[0, 4, 15, 20]`,         C=`[15, 17, 18]`
- `1`:  R=`[2, 12, 22, 24]`,        C=`[11, 12]`
- `2`:  R=`[3, 13, 23, 24]`,        C=`[13, 14]`
- `3`:  R=`[1, 4, 21]`,             C=`[11, 14, 16, 19]`
- `4`:  R=`[6, 9, 21]`,             C=`[0, 6, 9, 21, 24]`
- `5`:  R=`[8, 13, 23, 24]`,        C=`[8, 9]`
- `6`:  R=`[2, 17, 19, 22, 24]`,    C=`[16, 17]`
- `7`:  R=`[1, 24]`,                C=`[0, 10, 15]`
- `8`:  R=`[5, 9, 10, 14, 20]`,     C=`[5, 7, 8]`
- `9`:  R=`[8, 18, 19, 23, 24]`,    C=`[23, 24]`
- `10`: R=`[11, 14]`,               C=`[6, 9, 11, 14]`
- `11`: R=`[19, 21]`,               C=`[15, 20]`
- `12`: R=`[0, 4, 5, 20]`,          C=`[0, 2, 3]`
- `13`: R=`[7, 17, 19, 22, 24]`,    C=`[21, 22]`
- `14`: R=`[0, 4, 10, 14, 20]`,     C=`[10, 12, 13]`
- `15`: R=`[3, 18, 19, 23, 24]`,    C=`[18, 19]`
- `16`: R=`[7, 12, 22, 24]`,        C=`[6, 7]`
- `17`: R=`[6, 24]`,                C=`[5, 20]`
- `18`: R=`[3, 8, 9, 23, 24]`,      C=`[3, 4]`
- `19`: R=`[1, 4, 6, 21]`,          C=`[1, 4]`
- `20`: R=`[16]`,                   C=`[15, 16, 19, 20, 21, 24]`
- `21`: R=`[11, 21]`,               C=`[5, 10]`
- `22`: R=`[5, 9, 15, 20]`,         C=`[20, 22, 23]`
- `23`: R=`[2, 7, 9, 22, 24]`,      C=`[1, 2]`

Prove (via fast bitmask/Bool evaluation — ZERO `native_decide`, ZERO `Classical.choice`!):
- `theorem watsonBB_partition24 : IsRectPartition (kron watsonB watsonB) 24 watsonBB_rects24`
- `theorem watsonBB_P_weight : rectPWeight watsonBB_rects24 = 89`
- `theorem watsonBB_Q_weight : rectQWeight watsonBB_rects24 = 65`
- `theorem watsonBB_PQ_sum : rectPWeight watsonBB_rects24 + rectQWeight watsonBB_rects24 = 154`
- `theorem watsonBB_rank_sum_le_24 : HasSumRankLe (kron watsonB watsonB) 24`

### 4. Constructive Projective Plane `PG(2, p)` for ALL Primes `p` + Constructive `NatPrime 157`
- `def NatPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d * d ≤ p → p % d ≠ 0`
- Prove `prime_dvd_mul : NatPrime p → p ∣ a * b → p ∣ a ∨ p ∣ b` (via `Nat.gcd` / Bézout in Pure-`Init`).
- Prove `prime_2`, `prime_3`, `prime_5`, `prime_7`, and **`prime_157 : NatPrime 157`** constructively!
- `def pg2Size (p : Nat) : Nat := p * p + p + 1`
- Define `PG2Vec (p : Nat)` (canonical 3-vectors `[x, y, 1]`, `[x, 1, 0]`, `[1, 0, 0]`) in explicit constructive bijection with `Fin (pg2Size p)`.
- Define `pg2Mat (p : Nat) : Mat (pg2Size p) (pg2Size p)` via `(a * x + b * y + c * z) % p == 0`.
- Prove UNIVERSALLY for EVERY prime `p`:
  - `theorem pg2Mat_symm : pg2Mat p i j = pg2Mat p j i`
  - `theorem pg2Mat_k22_free (hp : NatPrime p) : IsK22Free (pg2Mat p)`
    (Use the clean 5-line cross-product / Lagrange vector triple product identity mod `p`: for canonical vectors `L1 ≠ L2`, `u = L1 × L2 ≢ 0 mod p`; any `P` orthogonal to both satisfies `P × u ≡ 0 mod p`; hence `P1 × P2 ≡ 0 mod p`, forcing `P1 = P2`!)
  - `theorem pg2Mat_col_weight (hp : NatPrime p) (j : Fin (pg2Size p)) : sumFin (fun i => b2n (pg2Mat p i j)) = p + 1`
    (Constructive modular inverse via extended Euclidean algorithm `extGcd` — ZERO `Classical.choice`!)
  - `theorem pg2Mat_row_weight (hp : NatPrime p) (i : Fin (pg2Size p)) : sumFin (fun j => b2n (pg2Mat p i j)) = p + 1`
  - `theorem pg2Mat_weight (hp : NatPrime p) : matWeight (pg2Mat p) = (p + 1) * pg2Size p`

### 5. `SUM`-Circuit Model, Cylinder-Cut Lower Bound, 3-Layer DAG Upper Bound, & Disproof of Find et al. Q1
- Define `structure SumCircuit (m n : Nat)` (topologically ordered acyclic DAG with `n` input sources `0 .. n-1`, `numInternal` internal nodes `n .. n+numInternal-1`, `m` output sinks `n+numInternal .. n+numInternal+m-1`, finite `edges : List (Nat × Nat)` where every `(u, v) ∈ edges` satisfies `u < v ∧ v < n + numInternal + m ∧ n ≤ v ∧ u < n + numInternal`).
- `def SumCircuit.wires (C : SumCircuit m n) : Nat := C.edges.length`
- Define exact `pathCount (C : SumCircuit m n) (u v : Nat) : Nat` by recursion on `v - u` (or `totalNodes - u`), counting directed paths from `u` to `v`.
- `def ComputesSum {m n : Nat} (C : SumCircuit m n) (M : Mat m n) : Prop := ∀ (i : Fin m) (j : Fin n), pathCount C j.val (n + C.numInternal + i.val) = b2n (M i j)`
- **Theorem 5A (Cylinder-Cut Lower Bound):**
  `theorem cylinder_cut_lower_bound {m n N r : Nat} (B : Mat m n) (H : Mat N N) (hB : ∀ k < r, ¬ HasSumRankLe B k) (hK22 : IsK22Free H) (hCol : ∀ j : Fin N, 2 ≤ sumFin (fun i => b2n (H i j))) (C : SumCircuit (m * N) (n * N)) (hC : ComputesSum C (kron B H)) : r * matWeight H ≤ C.wires`
  (Use the exact monotone-cut proof: classify nodes by `outBlockCard w`, take cut edges `E_cut = {(u,v) ∈ C.edges | outBlockCard u ≥ 2 ∧ outBlockCard v = 1 ∧ inBlockCard u = 1}`, show every `(x, y)` with `H x y = true` yields a disjoint rectangle partition of `B` indexed by `E_cut(x, y)`, so `|E_cut(x, y)| ≥ r`, and sum over all `matWeight H` disjoint pairs `(x, y)`!)
- **Theorem 5B (3-Layer DAG Upper Bound):**
  Construct `threeLayerDAG` explicitly for any `IsRectPartition A r rects` and `H : Mat N N`, and prove:
  - `theorem threeLayerDAG_computes : ComputesSum (threeLayerDAG rects H) (kron A H)`
  - `theorem threeLayerDAG_wires : (threeLayerDAG rects H).wires = r * matWeight H + (rectPWeight rects + rectQWeight rects) * N`
  Also provide `reassocCircuit` (explicit input/output index permutation preserving `wires`) so a circuit for `kron (kron B B) H` immediately yields a circuit with the SAME wire count for `kron B (kron B H)`!
  And construct `blockDiagDAG` (`N` disjoint copies) giving `ComputesSum` for `kron (idMat N) M` (and via reassociation, `kron (kron (idMat N) B) (kron B H)`) with `N * C.wires` wires!
- **Theorem 5C (Main Disproof Theorems of Find et al. `arXiv:1304.0513` Q1):**
  1. **Universal Unequal-Size Disproof (ALL primes `q ≥ 157`, in fact all primes `q ≥ 154`):**
     For every prime `q ≥ 157`, let `A_q := kron watsonB (pg2Mat q)` and `N := pg2Size q`:
     - `theorem find_q1_unequal_lower_bound (q : Nat) (hq : NatPrime q) (C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q)) (hCA : ComputesSum C_A (kron watsonB (pg2Mat q))) : 25 * (q + 1) * pg2Size q ≤ 5 * C_A.wires`
     - `theorem find_q1_unequal_disproof (q : Nat) (hq : NatPrime q) (hq157 : 157 ≤ q) : ∃ C_BA : SumCircuit (5 * (5 * pg2Size q)) (5 * (5 * pg2Size q)), ComputesSum C_BA (kron watsonB (kron watsonB (pg2Mat q))) ∧ C_BA.wires = (24 * (q + 1) + 154) * pg2Size q ∧ ∀ C_A : SumCircuit (5 * pg2Size q) (5 * pg2Size q), ComputesSum C_A (kron watsonB (pg2Mat q)) → C_BA.wires + (q - 153) * pg2Size q ≤ 5 * C_A.wires ∧ C_BA.wires < 5 * C_A.wires`
  2. **Universal Equal-Size Disproof (`I_N ⊗ B` and `A_q = B ⊗ H_q`, BOTH `5N × 5N`!):**
     For every prime `q ≥ 157`, let `N := pg2Size q`:
     - `theorem find_q1_equal_size_disproof (q : Nat) (hq : NatPrime q) (hq157 : 157 ≤ q) : (∀ k < 5 * N, ¬ HasSumRankLe (kron (idMat N) watsonB) k) ∧ HasSumRankLe (kron (idMat N) watsonB) (5 * N) ∧ ∃ C_eq : SumCircuit ((N * 5) * (5 * N)) ((N * 5) * (5 * N)), ComputesSum C_eq (kron (kron (idMat N) watsonB) (kron watsonB (pg2Mat q))) ∧ C_eq.wires = (24 * (q + 1) + 154) * N * N ∧ ∀ C_A : SumCircuit (5 * N) (5 * N), ComputesSum C_A (kron watsonB (pg2Mat q)) → C_eq.wires + (q - 153) * N * N ≤ (5 * N) * C_A.wires ∧ C_eq.wires < (5 * N) * C_A.wires`
  3. **Concrete Certified `q = 157` Instantiations (Exact Integer Bounds, ZERO External Oracle!):**
     - `pg2Size 157 = 24807`, `5 * pg2Size 157 = 124035`, `matWeight (pg2Mat 157) = 3919506`
     - Unequal-size `q = 157`: `C_BA.wires = 97888422`, `5 * C_A.wires ≥ 97987650`, strict gap `≥ 99228` (and strictly beats the `157`-overhead upper bound `97962843`, gap `≥ 24807`!).
     - Equal-size `q = 157`: `C_eq.wires = 2428318084554`, `124035 * C_A.wires ≥ 2430779633550`, strict gap `≥ 2461548996` (and strictly beats the `157`-overhead upper bound `2430164246301`, gap `≥ 615387249`!).
  4. **Sharpness / Crossover & Asymptotic Squeeze Identity:**
     - `theorem crossover_sharp_154 : (24 * (153 + 1) + 154 = 25 * (153 + 1)) ∧ (24 * (154 + 1) + 154 < 25 * (154 + 1))`
     - `theorem crossover_sharp_157 : (24 * (156 + 1) + 157 = 25 * (156 + 1)) ∧ (24 * (157 + 1) + 157 < 25 * (157 + 1))`
     - `theorem asymptotic_squeeze_24_25 (q : Nat) : 25 * (24 * (q + 1) + 154) = 24 * (25 * (q + 1)) + 3850`

## Verification Checklist Before Finishing
1. Run `lake build SumOrGap` and verify exit code `0` and ZERO warnings.
2. Run `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh SumOrGap` and verify exit code `0`.
3. Check `#print axioms` on ALL main theorems via a temporary `lean --stdin` check (do NOT leave stray temp files) confirming ZERO `sorryAx`, `Classical.choice`, or `Lean.ofReduceBool`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SUMORGAP_WORKER_RECEIPT.md` summarizing theorem count, axiom footprint, `lake build` RC, and `leanchecker --fresh` RC.
