import Ising.Shared.HighField.LatticeGas.MayerBulkLimit
import Ising.Shared.HighField.LatticeGas.GasBulkForm

/-!
# The form of the Mayer coefficients: statement C37 of `Challenge_full.lean`
-/

open Filter Topology
open scoped Polynomial

namespace Ising3D

set_option linter.unusedVariables false in
/-- **C37** (Theorem R9-LY, preamble): `b_n(K) = e^{-12Kn} B_n(e^{4K})` with `B_n ∈ ℚ[t]`. -/
theorem mayerCoeff_form (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : ℚ[X], ∀ K : ℝ,
      mayerCoeff n K =
        Real.exp (-12 * K * n) * (B.map (algebraMap ℚ ℝ)).eval (Real.exp (4 * K)) := by
  choose BT hBT using fun T : Finset Site ↦ exists_poly_coeff_bulkWeight T n
  refine ⟨∑ T ∈ normClusters n, BT T, fun K ↦ ?_⟩
  have hlim : mayerCoeff n K = ∑ T ∈ normClusters n, PowerSeries.coeff n (bulkWeight K T) :=
    (tendsto_gasLogCoeff_box_div K n).limUnder_eq
  rw [hlim, Polynomial.map_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ hBT T K

end Ising3D
