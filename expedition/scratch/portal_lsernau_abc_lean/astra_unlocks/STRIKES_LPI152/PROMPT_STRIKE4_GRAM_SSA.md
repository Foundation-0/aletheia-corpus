# STRIKE 4 (LPI-152): Formalize Prime-Power Brownian-Gram Determinant/Inverse Theorem + Peel Gaussian-Layer GHZ Submodularity / SSA Seam

## Context & Primary Sources
- Working repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`
- Reference notes:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/LPI151_ASTRA_SEAM_DEEPDIVE.md` (§2.3 Prime-power Gram matrix + `## Rescued Tail` noting item_55 GHZ submodularity / Gaussian SSA!)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/lpi151_astra.log` (grep for `GHZ`, `submodular`, `SSA`, `strong`, `item_55`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/New/Model/Gaussian/` (find the exact GHZ submodularity / SSA Lean theorems!)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/New/Lift/FullNorm/Rules.lean` & `New/Lift/DigitPoint/Basic.lean`

## Objective — TWO Deliverables
### Part A: Lean 4 Formalization (`BrownianGramDirichlet.lean`)
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean` proving cleanly in Lean 4 (ZERO `sorry`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`):
1. For any finite monotone clock sequence `0 = t_0 ≤ t_1 ≤ ... ≤ t_W` with increments `δ_i = t_i - t_{i-1} > 0`, the Brownian covariance Gram matrix `G_{ij} = t_{min(i,j)}` satisfies:
   - `det G = ∏_{i=1}^W δ_i > 0` (positive definiteness + exact determinant),
   - Explicit tridiagonal inverse `G⁻¹` and discrete Cameron–Martin / Dirichlet-energy quadratic form: `vᵀ G⁻¹ v = ∑_{i=1}^W (v_i - v_{i-1})² / δ_i` (with `v_0 = 0`),
   - Exact instantiation to the `abc-lean` Eq. `(A)` clock `t_i = (log q) * E(i)` where `δ_i = (log q) * Pr(U ≤ i - 1)` (importing `New/Lift/FullNorm/Rules.lean` or `New/Vojta/AuxiliaryPolynomial/Gibbs.lean` where clean, or proving both the general Mathlib theorem and the exact bridge lemma!).
2. **CRITICAL LEAN SERIALIZATION (`K-06`):** Always run Lean checks via:
   `flock /tmp/aletheia_lean_abc.lock lake env lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean`
   from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`. NEVER run full `lake build`.

### Part B: Forensic & SOP-25/SOP-27 Peel of the Gaussian-Layer GHZ Submodularity / SSA Seam
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/GAUSSIAN_GHZ_SSA_PEEL.md`:
1. Locate EVERY theorem in `repo/src/New/Model/Gaussian/` (and related dirs) concerning intersecting GHZ supports, submodularity, or Strong Subadditivity (SSA), with exact `file:line` citations and verbatim Lean signatures!
2. Solve the **`SOP-25` Expectation Mismatch**: earlier `S2`/`S6B` proved an exact obstruction between raw `Seed` functionals (`map_add_eq_mul'`) and holographic SSA. **HOW and WHY does genuine submodularity / SSA emerge downstream in `Model/Gaussian/`?!** What exact mathematical transformation (self-rate subtraction `(C(x,x)+C(y,y))/2 - C(y,x)`? taking log-rank/asymptotic rate? restriction to Gaussian/GHZ states?) turns the multiplicative obstruction into an emergent SSA / submodularity theorem?
3. Does this reopen a rigorous (Law-5 bare-operator) bridge to **holographic entropy cones / Ryu–Takayanagi / quantum marginals**, or where is the exact boundary of validity? Give a sharp falsifiable kill gate!

### Part C: Summary
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE4_SUMMARY.md` (STRICTLY <= 30 lines).
