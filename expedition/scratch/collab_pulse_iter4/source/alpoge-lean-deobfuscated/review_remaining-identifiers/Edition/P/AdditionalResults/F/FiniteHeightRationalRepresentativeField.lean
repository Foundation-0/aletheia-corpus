/- Reading edition
Specializes a subfield construction to the prime field and proves that tuples of
finite-height elements with eventually rational representatives have finite height.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.U.UltraproductSubfieldsAndDerivationFrames
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace DerivationHeights.TensorHeightEstimates
open SupplementaryConditions MvPolynomial Module IntermediateField Filter BoundContext ArithmeticBackground ENNReal
noncomputable section

def primeFieldContext (σ : InfiniteDepthScaling) : SupportingContext.HeightAndValuationLemmas.NegligibleNumberFieldFamily where
  σ := σ
  K _ := ⟨⊥, inferInstance⟩
  neg _ := (σ.ultralimit_eq_scaled_ultralimit_of_real _).trans (σ.scaled_ultralimit_const_eq_zero ofReal_ne_top)
theorem supported_iff_rat_rep_and_finite_height (σ : InfiniteDepthScaling) (a : σ.Q) : (primeFieldContext σ).Support2 a ↔ firstRadius a ∧ σ.indicatorWeight ![1, a] ≠ ⊤ :=
  and_congr_left fun _ => eventually_congr (.of_forall fun _ => IntermediateField.mem_bot.trans (exists_congr fun _ => eq_comm))
theorem exists_subfield_algebraic_finite (σ : InfiniteDepthScaling) : ∃ T : Subfield σ.Q, ∀ a, a ∈ T ↔ firstRadius a ∧ σ.indicatorWeight ![1, a] ≠ ⊤ :=
  (primeFieldContext σ).exists_subfield_iff_supportedOn.imp fun _ h a => (h a).trans (supported_iff_rat_rep_and_finite_height σ a)
theorem tuple_height_ne_top_of_coordinates (σ : InfiniteDepthScaling) {ι : Type} [Fintype ι] (a : ι → σ.Q) (h : ∀ i, firstRadius (a i) ∧ σ.indicatorWeight ![1, a i] ≠ ⊤) : σ.indicatorWeight a ≠ ⊤ :=
  (primeFieldContext σ).tuple_height_ne_top_of_coordinates a fun i => (supported_iff_rat_rep_and_finite_height σ _).2 (h i)

end
end DerivationHeights.TensorHeightEstimates
