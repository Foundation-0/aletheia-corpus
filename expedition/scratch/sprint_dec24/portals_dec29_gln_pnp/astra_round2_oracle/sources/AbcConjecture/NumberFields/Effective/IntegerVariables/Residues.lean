import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Var
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E

theorem confRes : ConfigurationResidues := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold Res
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (ShearDivision.totalVariation_residues_le_add hl (fun α => (Q α : ℤ)) hQ' (Measure.pi fun α => boxLaw (z α))).trans ?_
  refine add_le_add ht ((totalVariation_pi_emod_le_sum z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, map_emod_one, totalVariation_self, le_refl]
  · exact totalVariation_boxLaw_emod_le (z α) (hQ α)

end AbcNumberFields.E.Var
