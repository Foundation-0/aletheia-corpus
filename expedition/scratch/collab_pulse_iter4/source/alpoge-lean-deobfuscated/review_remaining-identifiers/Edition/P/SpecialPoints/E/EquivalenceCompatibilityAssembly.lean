/- Reading edition
Combines compatibility and size bounds to establish an equivalence property at the
iterated scale.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.S.SummableIntegerCoordinateWeights
import P.PureShimura.P.PeriodDomainEquivalence

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.rowProfile
open PureShimura2 K FinitenessEstimates.encodedChartWitness
theorem convolveMatrix (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (co : ProjectiveThetaImageInvariance F) (sz : QuadraticFormGrowthAtPeriodPoints F) : SummableGramOverCongruence (hxPolar F) := fun D R b s l => by
  obtain ⟨c, -⟩ := forAllPeriodPoints.at co g s 0 1
  obtain ⟨z, -⟩ := forAllPeriodPoints.at sz g s 0 1
  obtain ⟨_, _, p, -⟩ := (cn D).2.2.2.2
  have s1 := bounded_datum_iterate g s 1
  replace l := (A_iterate_le_iterate g R (i := 1) (j := 9) (k := 2)).trans (iterate_le_of_scale_le g l)
  generalize F^[1] R = r at c z s1 l
  have : levelPowerOperator (hcLe3 s1.1) D.n 0 := ⟨s1.2.1.1⟩
  have k := DomainPointBounds.sum_prod_inv_sq_le_four_pow (f := fun (γ : D.level2 3) (q : Fin D.n × Fin D.n) => γ.1.1 q.1 q.2) fun γ δ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  have n : ∀ γ : D.level2 3, 0 ≤ ∏ q : Fin D.n × Fin D.n, ((1 + |(γ.1.1 q.1 q.2 : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  refine ⟨2 * Fintype.card (Fin D.n × Fin D.n), (le_affineLineGrading_of_le (hcLe3 s1.1) _ 9).trans l, _, (summable_of_sum_le n k).mul_left
    ((1 + r * (1 + r) : ℝ) ^ (2 * Fintype.card (Fin D.n × Fin D.n))), ?_, fun y m γ => ?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le n k) (by positivity)).trans (by exact_mod_cast (le_affineLineGrading_of_le (hcLe3 s1.1)
      ((1 + r * (1 + r)) ^ (2 * Fintype.card (Fin D.n × Fin D.n)) * 4 ^ Fintype.card (Fin D.n × Fin D.n)) 9).trans l)
  obtain ⟨p0, p1, -⟩ := p _ (arithmeticAction_mem_of_terms γ m)
  rw [← mul_assoc, ← mul_pow]
  refine DomainPointBounds.pow_le_mul_prod_inv_sq p0.le fun q => ?_
  have a : |(γ.1.1 q.1 q.2 : ℝ)| ≤ r * ((1 + ‖act2 γ.1 y‖) * (1 + ‖y‖)) := (z y m).2.2 _ (isAutomorphism_of_mem_congruence γ.2).1 q.1 q.2
  nlinarith [mul_le_mul_of_nonneg_right a p0.le, norm_nonneg y, mul_le_mul_of_nonneg_left (add_le_add p1 (c _ (arithmeticAction_mem_of_terms γ m)).1)
    (by positivity : 0 ≤ r * (1 + ‖y‖))]
end PureShimuraBounds2.ValuationMatrixBounds.rowProfile
