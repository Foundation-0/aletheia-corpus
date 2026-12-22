# LPI-283-G4 (GREEN Pure Spectral Graph Theory): Positive & Negative Square Energy Conjecture (Elphick-Farber-Goldberg-Wocjan 2016) — Cones, Arbitrary Joins, and Extremal Obstruction Frontier

**Domain:** Pure spectral graph theory (adjacency eigenvalues `lambda_1 >= ... >= lambda_n` of connected graphs `G`, positive square energy `s^+(G) = sum_{lambda_i > 0} lambda_i^2`, negative square energy `s^-(G) = sum_{lambda_i < 0} lambda_i^2`, conjecture `min(s^+(G), s^-(G)) >= n - 1`).

## Existing Local Context to Inspect
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/pos_sq_energy/`:
- `REPORT_SQUARE_ENERGY.md` (already proved: Theorem 1 `s^+ >= ab >= n - 1` for every join; Lemma 3 `K_{p,q}` edge-module lemma; Theorem 5 `s^- >= n - 1` for every connected cograph; Theorem 6 `s^- >= n` for connected cographs with no dominating vertex; Theorem 7 `s^- >= n` for joins with matched independent partitions; Theorem 8 Bollobas-Nikiforov equality for complete multipartite; Proposition 9 star-plus-triangle excess `-> 0`)
- `SquareEnergyBounds.lean`
- `verify_square_energy.py`

**Open frontier explicitly flagged in `REPORT_SQUARE_ENERGY.md`:**
1. **`s^-(G v K_1) >= n - 1` for EVERY cone** (a graph with a universal / dominating vertex, arbitrary base graph `H` on `n - 1` vertices)!
2. **`s^-(G_1 v G_2) >= n` for EVERY join of two graphs with no dominating vertex** (arbitrary sides `G_1, G_2` of sizes `a, b >= 2`, or sharp characterization of the minimum over all joins)!
3. **Wider connected graph classes beyond cographs** (e.g., threshold graphs, split graphs, chordal graphs, regular graphs, bipartite/unicyclic/bicyclic perturbations, or exact structural mechanism for why `s^-` approaches `n - 1` on stars/star-plus-triangle!).

## Time-Boxed Scientific Objective (Complete All Deliverables Within 900s!)
Push directly beyond `REPORT_SQUARE_ENERGY.md` on the open cone & arbitrary-join frontier for `s^-(G)`:

1. **Attack Cones (`s^-(H v K_1) >= |V(H)|`) and Arbitrary Joins (`s^-(G_1 v G_2)`):**
   - Use exact spectral tools: Cauchy interlacing, Courant-Fischer / Rayleigh-Ritz variational characterization `s^-(A) = max_{P >= 0, tr(P^2) <= 1} ...` or `s^-(A) = min_{X >= 0} ||A - X||_F^2` (squared Frobenius distance to the PSD cone!), Schur complements, rank-2 bordered-matrix secular equations for `H v K_1` (`A = [[A_H, j], [j^T, 0]]`), and twin/edge-module projections!
   - **Key clue to test first:** For a cone `G = H v K_1` with `|V(H)| = m = n - 1`, if we project `A` onto subspaces or take `X >= 0` approximating `A`, note that `s^-(G) = ||N||_F^2 = min_{X >= 0} ||A - X||_F^2`. Wait: for any PSD `X = [[X_H, v], [v^T, c]]`, by Schur complement `X_H >= (1/c) v v^T`! Minimizing `||A_H - X_H||_F^2 + 2 ||j - v||_2^2 + c^2` over `c > 0, v, X_H >= (1/c) v v^T` turns `s^-(H v K_1)` into an EXPLICIT exact matrix variational problem (and dual SDP: `s^-(A) = sup_{Y >= 0, ||Y||_F <= 1} (-tr(A Y))^2` = `sup_{Y >= 0} (-tr(A Y))^2 / tr(Y^2)`!).
   - Test BOTH sides:
     - **Prove `s^-(H v K_1) >= n - 1` for ALL cones** (or for the broadest provable class, e.g., via an explicit rank-1/rank-2/PSD dual test matrix `Y >= 0` giving `(-tr(A Y))^2 / tr(Y^2) >= m` or exact interlacing + trace inequalities!), AND/OR prove `s^-(G_1 v G_2) >= n - 1` (or `>= n` without dominating vertex) for ALL joins!
     - **Adversarially test small & extremal graphs** (all connected graphs up to `n = 8`, cones over disconnected/regular/dense/bipartite/star-plus-clique bases up to `n = 20`, joins of arbitrary graphs) to find the exact sharpness families and make sure NO candidate lemma is false!
   - Be 100% honest on scope and novelty (`N0`/`N1`/`N2`; note prior art honestly without hallucinating citations).

2. **Exact-Arithmetic Python Verifier (`verify_efgw_cones_joins.py`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/efgw_square_energy/verify_efgw_cones_joins.py` verifying all algebraic/exact-rational inequalities, exact dual-matrix Rayleigh-quotient certificates (`int`/`Fraction`), extremal sharpness families, and adversarial tamper tests (ZERO bare `assert`s; `raise RuntimeError(...)` on failure).
   - Verify all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) produce bit-identical stdout SHA-256!

3. **Standalone Lean 4 Formalization (`SquareEnergyConesJoins.lean`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/efgw_square_energy/SquareEnergyConesJoins.lean` formalizing the core algebraic/variational inequality with ZERO `sorry` (verify compile status against Lean 4 in `[REDACTED_SECRET:unix_home_path]/Projects/math0` or PATH if available, and report compile/axiom status honestly!).

4. **Deliverables (Strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/efgw_square_energy/`):**
   - `REPORT_LPI283_G4_EFGW.md`
   - `verify_efgw_cones_joins.py`
   - `SquareEnergyConesJoins.lean`
   - `RECEIPT_LPI283_G4.md` (**strictly <= 30 lines**: Verdict, exact theorems proved, scope, extremal cases, check counts, tamper-test counts, verifier SHA-256, 3-mode R4 stdout SHA-256, Lean compile/axiom status).
