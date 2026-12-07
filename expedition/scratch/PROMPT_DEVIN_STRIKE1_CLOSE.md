# Surgical Final Closure — Strike 1 (`SumOrGap154Tighten.lean`, Last ~150 Lines)

Work ONLY inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike1_sum_or_gap/`.
`SumOrGap154Tighten.lean` (`3,000` lines, `231` public theorems, `0` private theorems, `0` warnings) ALREADY proves:
- `watsonBB_rects24` (`|P|=63, |Q|=85, |P|+|Q|=148 < 154 < 157`, 625-cell exact partition),
- `watsonB_rank_sum_eq_5` (`¬ HasSumRankLe 5 5 watsonB 4` and `HasSumRankLe 5 5 watsonB 5`),
- `prime_2/3/5/7/149/151/157` & `not_prime_power_148`,
- Universal `PG(2, p)`: `pg2Mat_symm`, `pg2Mat_k22_free`, `pg2Mat_row_weight`, `pg2Mat_col_weight`, `pg2Mat_weight = (p + 1) * pg2Size p`,
- Constructive `threeLayerDAG_computes` (`ComputesSum (threeLayerDAG N H) 25 25 N N watsonBB H`), `threeLayerDAG_wires` (`= 24 * matWeight N N H + 148 * N`), and `copiesDAG_wires` (`= n * C.wires`)!

Add ONLY the final cylinder-cut lower bound & universal `q ≥ 148` Find et al. Q1 disproofs (KEEP **100% LITERAL `[]` AXIOMS** on EVERY single theorem — ZERO `propext`, ZERO `Quot.sound`, ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `simp`/`dsimp`/`set_option`/`native_decide`, ZERO `private theorem`, ZERO warnings!):

1. **Constructive Acyclic `SUM`-DAG & Cylinder-Cut Lower Bound (`cylinder_cut_lower_bound`):**
   - Notice `SumCircuit` is our constructive upper-bound circuit algebra (`threeLayerDAG`, `copiesDAG`).
   - Either prove the cylinder-cut lower bound directly for an explicit finite acyclic `SUM`-DAG structure `SumDAG (m n : Nat)` (vertices `Fin V`, directed acyclic edge list `edges` with `u < v`, exact path-count `dagPathCount`, `DAGComputesSum D M`, showing: (a) `cylinder_cut_lower_bound`: for any `B` with `∀ k < r, ¬ HasSumRankLe m n B k`, any `K_{2,2}`-free `H` with col weights `≥ 2`, and any `SumDAG` computing `B ⊗ H`, `r * matWeight H ≤ D.edges.length`; AND (b) `threeLayerDAG` / `copiesDAG` embed into `SumDAG` with exact wire count `24 * matWeight H + 148 * N` and `N * (24 * matWeight H + 148 * N)` — OR prove the equivalent constructive `cylinder_cut_lower_bound` directly on `SumCircuit`!).
   - **Important:** Do NOT use `by_cases` or `omega` where it introduces `propext` — use constructive `Bool` decidability (`cases h : ...`) and `Nat` lemmas so EVERY theorem stays **100% literal `[]` axioms**!
2. **Universal `q ≥ 148` & Certified `q = 149` / `q = 157` Find et al. Q1 Disproofs:**
   - `find_q1_148_unequal_disproof`: `∀ q, NatPrime q → 148 ≤ q → ∃ C_BA` computing `watsonB ⊗ (watsonB ⊗ pg2Mat q)` with `wires = (24 * (q + 1) + 148) * pg2Size q` such that for ANY `C_A` computing `watsonB ⊗ pg2Mat q`, `C_BA.wires + (q - 147) * pg2Size q ≤ 5 * C_A.wires` and `C_BA.wires < 5 * C_A.wires`!
   - `find_q1_148_equal_disproof`: same for equal-size `I_N ⊗ watsonB` vs `watsonB ⊗ pg2Mat q` with strict wire gap `(q - 147) * (pg2Size q)^2`!
   - `find_q1_q149_certified` (instantiating `prime_149`: `83,771,548 < 83,816,250`, gap `44,702`; equal `1,872,377,869,348 < 1,873,377,003,750`, gap `999,134,402`) and `find_q1_q157_certified` (`97,739,580 < 97,987,650`, gap `248,070`; equal `2,424,625,761,060 < 2,430,779,633,550`, gap `6,153,872,490`)!
3. **Final Verification & Cleanup (MANDATORY):**
   - Delete ALL temporary scratch `.lean` files (`DivTest*.lean`, `EuclidTest.lean`, `ModTest.lean`, `PGRowTest.lean`, `PGScratch.lean`, `PGSpecTest.lean`, `Probe*.lean`, `SumTest.lean`).
   - Update `VerifyAxioms.lean` with exact 1-to-1 `#print axioms` for EVERY theorem in `SumOrGap154Tighten.lean` (`0` private theorems!).
   - Run `lake build` (`RC=0`, **`0` warnings**), `lake env lean VerifyAxioms.lean > axioms.log` (confirm **100% `does not depend on any axioms`**!), and `lake env "$HOME/.local/bin/leanchecker" --fresh SumOrGap154Tighten` + `VerifyAxioms` (BOTH `RC=0`!).
   - Remove `.lake/` and `__pycache__/`. Write `STRIKE1_RECEIPT.md`.
