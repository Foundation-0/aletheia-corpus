# Strike 1 Verification Receipt (`SumOrGap154Tighten.lean`)

- **Toolchain:** Pure-`Init` Lean `4.36.0` (`leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`, zero Mathlib, zero `import`s in `SumOrGap154Tighten.lean`).
- **Build & Kernel Verification:**
  - Isolated `lake build` (`7` jobs): `RC=0`, `0` errors, `0` warnings.
  - Live `VerifyAxioms.lean` (`axioms.log`): **`306/306` public theorems** (`0` private theorems) report `does not depend on any axioms` (100% literal `[]`, `0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorryAx`, `0 B` stderr).
  - Independent kernel replay: `lake env leanchecker --fresh SumOrGap154Tighten` (`RC=0`), `lake env leanchecker --fresh VerifyAxioms` (`RC=0`).
- **Headline Result (`N1` Kernel-Certified `|P| + |Q| = 148` Construction for Find et al. `arXiv:1304.0513` Q1):**
  - Exhibits a kernel-certified 24-rectangle disjoint partition of `watsonB ⊗ watsonB` achieving **`|P| = 63, |Q| = 85, |P| + |Q| = 148`** (`225` ones covered once, `400` zeros untouched, `0` overlaps), strictly satisfying `148 < 154 < 157` (`watsonBB_rects24_strictly_below_154`, `watsonBB_rects24_strictly_below_157`); Lean certifies the explicit construction and arithmetic inequalities, while comparison to prior `154` and `arXiv:1304.0513` `157` constructions is external bibliographic context.
  - **Lowers the minimal prime crossover in the `PG(2, q)` construction from `q = 157` (`N = 24,807`) down to `q = 149` (`N = 22,351`, `5 N = 111,755`, `|H_149| = 3,352,650`)**, proved end-to-end with `watsonB_rank_sum_eq_5` (score-`643` lower bound), `prime_149`, `not_prime_power_148`, universal `PG(2, p)` (`pg2Mat_symm`, `pg2Mat_k22_free`, `pg2Mat_weight`), `cylinder_cut_lower_bound`, `threeLayerDAG_computes`/`wires`, `copiesDAG_computes_diag`/`wires`, and universal disproofs `find_q1_148_unequal_disproof` & `find_q1_148_equal_disproof`.
  - Certified `q = 149` bounds: unequal `83,771,548 < 83,816,250` (gap **`44,702 = 2 N_149`**, ratio `1874/1875`); equal `1,872,377,869,348 < 1,873,377,003,750` (gap **`999,134,402 = 2 N_149^2`**).
  - Certified `q = 157` bounds: unequal `97,739,580 < 97,987,650` (gap **`248,070 = 10 N_157`**, `10x` reference `157` gap / `2.5x` `154` gap, ratio `394/395`); equal `2,424,625,761,060 < 2,430,779,633,550` (gap **`6,153,872,490 = 10 N_157^2`**).
- **3x `-I` Python & Hygiene:**
  - `verify_sum_or_gap_tighten.py --check`: bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error` (`0 B` stderr, SHA-256 `86fa5af3ab20cdfb3617cf54214d2e30240ac069c021bf1134c0d1e44585c4c6`).
  - `test_sum_or_gap_tighten.py`: `OK` across all 3 isolated modes (`0 B` stderr).
  - `aletheia audit-check --lean-audit --allow-project-import SumOrGap154Tighten --safety-scan --include-host-hygiene`: **`PASS` (`0` findings, `0 .lake/`, `PYCACHE=0`)**.
