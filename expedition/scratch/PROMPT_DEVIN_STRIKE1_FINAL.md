# Finalizer Pass (Last 10%) — Strike 1 (`SumOrGap154Tighten.lean`)

Work ONLY inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike1_sum_or_gap/`.
`SumOrGap154Tighten.lean` (`2,244` lines, `180` public theorems, `0` private theorems) ALREADY builds cleanly with the complete `|P|=63, |Q|=85, |P|+|Q|=148 < 154 < 157` partition, `watsonB_rank_sum_eq_5`, `prime_149/151/157`, `not_prime_power_148`, `pg2Mat_row_weight`, `pg2Mat_col_weight`, `pg2Mat_weight`, and `pg_aff_common_lines_unique`!

Finish ONLY these exact final steps (KEEP **100% LITERAL `[]` AXIOMS** on EVERY theorem, ZERO `private theorem`, ZERO `simp`/`dsimp`/`set_option`/`native_decide`, ZERO warnings!):

1. **Clean the 3 tiny warnings & stray inline `#print axioms`:**
   - Remove the inline `#print axioms cong_slope_gap` around line 2174.
   - Prefix unused variables `hx2`, `hy1`, `hy2` around lines 2183–2184 with `_` (or remove unused binders) so `lake build` has **0 warnings**!
2. **Finish `pg2Mat_k22_free` + Constructive `SumCircuit` + Universal `q >= 148` Find et al. Q1 Disproofs (keep it concise and fast to compile!):**
   - Finish `pg2Mat_symm` and `pg2Mat_k22_free` (using `pg_aff_common_lines_unique` already proved at line 2211 plus the simple infinity/pole cases!).
   - Define the clean constructive acyclic `SumCircuit` (`wires`, `pathCount`, `ComputesSum`), prove the cylinder-cut lower bound (`r * matWeight H ≤ C.wires` when `H` is `K_{2,2}`-free and `rank_SUM(B) ≥ r`), construct the 3-layer DAG `threeLayerDAG` realizing `(P ⊗ I_N)(I_24 ⊗ H)(Q^T ⊗ I_N)` with `wires = 24 * matWeight H + 148 * N`, and prove:
     - `find_q1_148_unequal_disproof` (`∀ prime q ≥ 148`: `C_BA.wires + (q - 147) * N ≤ 5 * C_A.wires`)
     - `find_q1_148_equal_disproof` (`∀ prime q ≥ 148`: `C_eq.wires + (q - 147) * N^2 ≤ 5 * N * C_A.wires`)
     - Concrete `q = 149` and `q = 157` circuit separation theorems instantiating `prime_149` and `prime_157`!
3. **100% `VerifyAxioms.lean`, Fresh Kernel Check, & Scratch Cleanup:**
   - Update `VerifyAxioms.lean` to `#print axioms` on EVERY single theorem in `SumOrGap154Tighten.lean` (exact 1-to-1 match, `0` private theorems!).
   - Delete ALL temporary scratch `.lean` files (`DivTest*.lean`, `EuclidTest.lean`, `ModTest.lean`, `PGRowTest.lean`, `PGScratch.lean`, `PGSpecTest.lean`, `Probe*.lean`, `SumTest.lean`), keeping ONLY `SumOrGap154Tighten.lean`, `VerifyAxioms.lean`, `axioms.log`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `verify_sum_or_gap_tighten.py`, `test_sum_or_gap_tighten.py`, and `STRIKE1_RECEIPT.md`!
   - Run `lake build` (`RC=0`, **`0` warnings**), `lake env lean VerifyAxioms.lean > axioms.log` (confirm **100% `does not depend on any axioms`**!), and `lake env "$HOME/.local/bin/leanchecker" --fresh SumOrGap154Tighten` + `VerifyAxioms` (BOTH `RC=0`!).
   - Remove `.lake/` and any `__pycache__/`. Write concise `STRIKE1_RECEIPT.md`.
