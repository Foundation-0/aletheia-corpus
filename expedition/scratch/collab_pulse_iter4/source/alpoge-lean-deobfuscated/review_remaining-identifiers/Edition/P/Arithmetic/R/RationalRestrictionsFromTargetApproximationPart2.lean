/- Reading edition
Derives rational restrictions from target approximation with an explicit error
contribution of 2Qα divided by exp zα for each denominator greater than one.
-/

import P.Arithmetic.I.IntegerCoordinateApproximationLawsPart2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.CoordIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels ArithmeticCore.E

theorem ratRestricts_of_target_approx : profileToUniformResidues := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold ControlData
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (ModularEquidistribution.tv_mod_le hl (fun α => (Q α : ℤ)) hQ' (Measure.pi fun α => uniformExpIntervalMeasure (z α))).trans ?_
  refine add_le_add ht ((tvDist_pi_box_mod_le_sum z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, map_mod_one_eq_uniformMod_one, total_variation_self, le_refl]
  · exact tvDist_box_mod_le (z α) (hQ α)

end ArithmeticCore.E.CoordIndex
