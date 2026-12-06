# PR Draft: `richardsondx/lean-stochastic-thermodynamics`

**Target:** `https://github.com/richardsondx/lean-stochastic-thermodynamics` (`MIT`, `isPrivate: false`, `isArchived: false`, 0 open PRs/issues)  
**Patch:** `lean-stochastic-thermodynamics.patch`

**Title:**
`Prove 3-state unicyclic steady-state TUR (G1) and relax diagonal flux positivity (G8)`

**Body:**

`lean/StochasticThermodynamics.lean` previously defined `TURBound` and `TURStatement` purely as unproved schemas while `FluxData` required strictly positive self-loops (`0 < F i i`), leaving `G1` and `G8` open in `GAP.md`. Because `OffDiagFluxData` only needs strict positivity off the diagonal and a 3-state unicyclic Markov ring admits closed-form Kirchhoff steady-state weights and Koza's martingale diffusion decomposition, both items can be established constructively inside Lean `v4.36.0` without breaking any existing definitions.

### Changes

- **`OffDiagFluxData` (`GAP.md` `G8`):**
  Adds `OffDiagFluxData` requiring `0 < F i j` and `0 < B i j` only for `i ≠ j`, proves `entropyTerm_diag_zero` unconditionally from `pairing : B i i = F i i` (covering zero self-loops `F i i = 0`), proves `offDiagEntropyProduction_nonneg` and `offDiagCurrent_antisymm`, and provides `FluxData.toOffDiagFluxData` while keeping `FluxData` intact for backward compatibility.
- **3-state unicyclic Markov ring & TUR (`GAP.md` `G1`):**
  Adds `Unicyclic3Rates` for arbitrary positive forward/backward transition rates `(p₀, p₁, p₂, q₀, q₁, q₂)` on `0 ↔ 1 ↔ 2 ↔ 0`, defines the Kirchhoff spanning in-tree weights `t₀, t₁, t₂` and stationary distribution `π₀ + π₁ + π₂ = 1`, proves `master_equation_stationary`, embeds the steady-state fluxes into `OffDiagFluxData (Fin 3)` (`offDiagEntropyProduction_eq_two_mul_entropyRate`), proves Koza's diffusion variance `diffusionVar` equals the martingale quadratic variation `(F₀ + B₀) c₀² + (F₁ + B₁) c₁² + (F₂ + B₂) c₂²` (`diffusionVar_pos`), proves the log-ratio bound `entropyTerm_ge_sq_div` and 3-term Cauchy-Schwarz `cauchy_schwarz_three`, and proves `Unicyclic3Rates.turBound` (no `TURBound` hypothesis) and `Unicyclic3Rates.turStatement` for `steadyCurrent ≠ 0`.
- **`GAP.md`, `README.md`, & Docstrings:**
  Updates `GAP.md` (`G1`, `G5`, `G8`, `Non-claims`), `README.md`, and `lean/StochasticThermodynamics.lean` module/definition docstrings to reflect the proved 3-state unicyclic process TUR and `OffDiagFluxData` (explicitly noting that `OffDiagFluxData` still requires positive fluxes on all distinct pairs `i ≠ j`), while keeping general multi-cycle finite graphs, path measures, zero-flux off-diagonal limits, and finite-time/fluctuation variants (`G1` general graphs, `G2..G7`) explicitly open. Also updates `push_neg at h` -> `push Not at h` for Mathlib `v4.36.0` compatibility.

### Verification

- `lake build StochasticThermodynamics` completes cleanly (`Lean v4.36.0`, `0` new warnings).
- `#print axioms` confirms the `12` key exported theorems (6 original + 6 new) depend only on `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` custom axioms).
- `leanchecker StochasticThermodynamics` and `leanchecker --fresh StochasticThermodynamics` both exit `0`, replaying every theorem and helper lemma in the module.
