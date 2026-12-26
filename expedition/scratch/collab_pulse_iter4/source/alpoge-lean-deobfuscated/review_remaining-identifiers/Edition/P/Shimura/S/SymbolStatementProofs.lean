/- Reading edition
Discharges the symmetric-coordinate determinant statement and the polynomial growth bound
for theta-type functions on the Siegel space. The bound uses a coordinatewise norm
estimate from analytic uniformization inputs.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.Shimura.S.SymmetricCongruenceDeterminant
import P.MixedShimura.P.PolynomialGrowthOnSiegelDomain

set_option autoImplicit false
namespace MixedShimura3.FinalAssembly.depth4
open Matrix Complex

theorem trivialCase : SymmetricCoordinateDeterminant := fun _ _ => symmetric_coords_det_formula
theorem bound_of_combined_polynomial_families : PolynomialGrowthBound2 := fun g M => by
  obtain ⟨C, c0, h⟩ := MixedShimura2.AnalyticUniformization.ThetaTensorPowerProperties.exists_norm_bound_pow g
  refine ⟨C ^ g, g, fun τ t => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_⟩
  have := h τ (1 + ∑ i, ∑ j, |Siegel2.hcLe2 τ i j|) (fun i => (((c i : ℕ) : ℚ) / M : ℚ)) (le_add_of_nonneg_right (by positivity))
    (dot_self_le_mul_quadratic_form t.2 (by positivity) (by
      rw [Fintype.sum_sum_type]
      refine le_add_of_nonneg_of_le zero_le_one (le_add_of_nonneg_of_le (by positivity) (Finset.sum_le_sum fun i _ => ?_))
      rw [Fintype.sum_sum_type]
      exact le_add_of_le_of_nonneg le_rfl (by positivity)))
  rw [← mul_pow]
  simpa only [MixedShimura2.realOrder, Siegel2.thetaConstantAtLevel, Siegel2.exceptionRateNNReal, ofReal_ratCast] using this

end MixedShimura3.FinalAssembly.depth4
