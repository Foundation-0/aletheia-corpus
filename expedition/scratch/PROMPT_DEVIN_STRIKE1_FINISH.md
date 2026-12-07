# Finishing Pass — Strike 1 (`SumOrGap154Tighten.lean`)

Work ONLY inside `$HOME/Projects/expedition/studies/f0-pure-math-frontier/strike1_sum_or_gap/`.
`SumOrGap154Tighten.lean` already builds cleanly (`0` warnings) with `100%` literal `[]` axioms for the `|P|=63, |Q|=85, |P|+|Q|=148` 24-rectangle disjoint partition, `rank_SUM(watsonB) = 5` (via the score-643 lower bound), primality of `149`/`151`/`157`, `not_prime_power_148`, and exact `q=149` and `q=157` integer arithmetic!

Complete these exact remaining items (ALL theorems MUST remain **100% literal `[]` axioms** — ZERO `propext`, ZERO `Quot.sound`, ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `simp`/`dsimp`/`set_option`/`native_decide`, ZERO `private theorem` so every theorem is audited in `VerifyAxioms.lean`!):

1. **Merge `PGScratch.lean` into `SumOrGap154Tighten.lean` (and delete `PGScratch.lean`):**
   - Finish and merge the universal constructive `PG(2, p)` incidence matrix `pg2Mat p` (`pg2Mat_symm`, `pg2Mat_k22_free`, `pg2Mat_row_weight = p + 1`, `pg2Mat_col_weight = p + 1`, `pg2Mat_weight = (p + 1) * pg2Size p` for all primes `p`).
   - Add the constructive acyclic `SumCircuit` model (`pathCount`, `ComputesSum`), constructive cylinder-cut lower bound (`r * matWeight H ≤ C.wires` for `K_{2,2}`-free `H` and `rank_SUM(B) ≥ r`), constructive 3-layer DAG `threeLayerDAG` realizing `(P ⊗ I_N)(I_24 ⊗ H)(Q^T ⊗ I_N)` with `wires = 24 * matWeight H + 148 * N`, and the universal Find et al. Q1 disproofs for ALL primes `q ≥ 148`:
     - `find_q1_148_unequal_disproof`: `C_BA.wires + (q - 147) * N ≤ 5 * C_A.wires` (strict `<` for `q ≥ 148`)
     - `find_q1_148_equal_disproof`: `C_eq.wires + (q - 147) * N^2 ≤ 5 * N * C_A.wires` (strict `<` for `q ≥ 148`)
     - Concrete `q = 149` (`N = 22351`, `83,771,548 < 83,816,250`, gap `44,702`; equal `1,872,377,869,348 < 1,873,377,003,750`, gap `999,134,402`) and `q = 157` (`97,739,580 < 97,987,650`, gap `248,070`; equal `2,424,625,761,060 < 2,430,779,633,550`, gap `6,153,872,490`) certified circuit theorems!
2. **Audit-Clean `VerifyAxioms.lean` & `axioms.log`:**
   - Ensure there are ZERO `private theorem` declarations in `SumOrGap154Tighten.lean` (make any helper theorems public so 100% of theorems are audited).
   - Update `VerifyAxioms.lean` so it runs `#print axioms` on **EVERY SINGLE theorem** in `SumOrGap154Tighten.lean`.
   - Run `lake build` (`0` errors, `0` warnings) and `lake env lean VerifyAxioms.lean > axioms.log` confirming **100% `does not depend on any axioms`** (ZERO non-empty axiom lines!).
   - Run `lake env $HOME/.local/bin/leanchecker --fresh SumOrGap154Tighten` AND `lake env $HOME/.local/bin/leanchecker --fresh VerifyAxioms` -> confirm BOTH exit `RC=0`!
3. **Python & Cleanup:**
   - Re-verify `verify_sum_or_gap_tighten.py --check` and isolated unittest discovery of `test_sum_or_gap_tighten.py` across all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) -> bit-exact JSON, `0 B` stderr.
   - Delete `PGScratch.lean`, `.lake/`, any temporary `.log` files (keep `axioms.log`!), and any `__pycache__/`.
   - Write a concise receipt inside this workspace: `STRIKE1_RECEIPT.md`.
