import Ising.PaperI.LowTemperature.Minor
import Ising.PaperI.LowTemperature.Slice

/-!
# Residual low-temperature gaps of the verifying audit (leaf of `CombQ2L*`)

The verifying audit (`evidence/audit3_2026_12_01/AUDIT4_verification_2026_12_01.txt`) found
two places of the low-temperature section of `manuscript/ising_obstructions_combined.tex`
where the library did not yet state what the tex says. Both are closed here.

* **LSp** (l.1329-1335, proof of Corollary `lt:cor:slices`): the finite-minor argument on the
  tex's own expressions `V^i ∏_j (δ^j 𝓕_LT)^{e_j}`: their linear independence over `ℂ(Q)`
  (`combQ2L_main_LSp_generic`), a nonzero minor `Δ(Q)` for every finite family
  (`combQ2L_main_LSp_minor`), `Δ(Q₀) ≠ 0` at transcendental `Q₀`
  (`combQ2L_main_LSp_minor_ne_zero`), and the conclusion for the slice
  (`combQ2L_main_LSp_slice`). Files `CombQ2LJet.lean`, `CombQ2LMinor.lean`.
* **C-LS3** (the slice clause of Corollary `lt:cor:slices`, l.1325-1327, with
  `lt:eq:fullpressure`, l.1297-1303): the slices at transcendental `Q₀` of the full pressure
  and of the full partition function per site, on arbitrary continuous local branches of the
  logarithms on any nonempty open subset of the punctured disc (`combQ2L_main_slice_branch`,
  `combQ2L_main_slice_branch_not_DFinite`), in particular on the branches of
  `combQL_main_fullPressure` (`combQ2L_main_slice_of_branch`). File `CombQ2LSlice.lean`.

The audit also asked whether the cited cluster-expansion theorem (entry KP, l.1246-1255) is
used for infinite polymer sets. It is not: the tex says "For every finite box the polymer set
is finite, so the theorem's integrability hypotheses hold", and the library's
`combQL_kp_cluster` is the theorem for a finite polymer set, which is the form used.
-/

set_option autoImplicit false

namespace Ising3D

/-- **LSp, independence before specialisation** (l.1333): the expressions
`V^i ∏_j (δ^j 𝓕_LT)^{e_j}` are linearly independent over `ℂ(Q)` in `ℂ(Q)⟦V⟧`. -/
alias combQ2L_main_LSp_generic := combQ2L_generic_linearIndependent

/-- **LSp, the minor** (l.1333-1334): for finitely many distinct expressions some choice of
rows gives a nonzero minor `Δ(Q) ∈ ℚ[Q]`. -/
alias combQ2L_main_LSp_minor := combQ2L_exists_minor

/-- **LSp, specialisation** (l.1334): a nonzero minor does not vanish at a transcendental
`Q₀`. -/
alias combQ2L_main_LSp_minor_ne_zero := combQ2L_minor_ne_zero_at

/-- **LSp, the row `N = 0`** (l.1335): a nonzero minor containing the constant expression uses
the row `N = 0`. -/
alias combQ2L_main_LSp_row_zero := combQ2L_minor_row_zero

/-- **LSp, conclusion** (l.1329-1335): for transcendental `Q₀` the slice `𝓕_LT(Q₀, V)`
satisfies no algebraic differential equation over `ℂ(V)`, for `θ = V d/dV` or `d/dV`. -/
alias combQ2L_main_LSp_slice := combQ2L_slice_not_ADE

/-- **C-LS3** (l.1325-1327 with l.1297-1303): the slices at transcendental `Q₀` of the full
pressure and of the full partition function per site, on arbitrary logarithm branches on a
nonempty open subset of the punctured disc, satisfy no algebraic differential equation over
`ℂ(V)`, for `θ` or `d/dV`. -/
alias combQ2L_main_slice_branch := combQ2L_slice_branch

/-- **C-LS3, linear form**: nor a linear differential equation. -/
alias combQ2L_main_slice_branch_not_DFinite := combQ2L_slice_branch_not_DFinite

/-- **C-LS3 for the branches of `combQL_main_fullPressure`** ("the corresponding chosen
branches", l.1327). -/
alias combQ2L_main_slice_of_branch := combQ2L_slice_of_branch

end Ising3D
