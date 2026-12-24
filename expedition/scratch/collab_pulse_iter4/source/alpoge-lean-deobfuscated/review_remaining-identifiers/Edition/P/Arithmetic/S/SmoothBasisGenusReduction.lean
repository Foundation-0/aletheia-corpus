/- Reading edition
Derives smoothness from regularity of a reindexed family of differential coefficients and
uses basis data to assemble a genus specialization reduction.
-/

module

public import P.Arithmetic.R.RegularDifferentialSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial ArithmeticResults.Curves2

namespace GenusReductionFromBasisInputs

theorem smooth_of_reindexed_regular {F K' : Type} [Field F] [Field K'] [Algebra F K'] {ι : Type} (basis10 : IntegralBasisData F K')
    (e : ι ≃ basis10.Index2) (f : ι → K') (hf : ∀ a, f a = basis10.s (e a)) (hreg : ∀ a, IsRegularDifferentialCoeff F basis10.t (f a)) :
    basis10.Smooth2 := by
  intro a'
  have h := hreg (e.symm a')
  rwa [hf, Equiv.apply_symm_apply] at h

end GenusReductionFromBasisInputs

open GenusReductionFromBasisInputs in
theorem genus_reduction_of_basis_inputs : GenusReductionFromBasisInputs := by
  intro hReduced exists_second_bound exists_function_field_basis hSpan hPeriod hEnergy k K _ _ _ _ G t y hK hG
  obtain ⟨𝓑, hBasis, hClosed⟩ := exists_function_field_basis k K hK t hG.transcendental
  obtain ⟨Γ₁, Γ', hReducedBound⟩ := hReduced k K G t y 𝓑 hG hBasis
  obtain ⟨Γ₂, hSecondBound⟩ := exists_second_bound hPeriod hEnergy k K G t y 𝓑 hK hG hBasis hClosed Γ'
  classical
  refine ⟨Γ₁ ∪ Γ₂, fun F _ _ z hz K' _ _ t' y' hG' => ?_⟩
  have hz₁ : HasFiniteFieldModel z Γ₁ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have hz₂ : HasFiniteFieldModel z Γ₂ := ⟨fun g hg => hz.1 g (Finset.mem_union_right _ hg), hz.2⟩
  obtain ⟨w, hw, hwAux, hwt, hwy, hreg⟩ := hSecondBound F z hz₂ K' t' y' hG'
  obtain ⟨basis10, e, hExtensionSpec11, hs⟩ := hReducedBound F z hz₁ K' t' y' hG' w hw hwAux hwt hwy
  have hBaseDataProperty : basis10.Smooth2 :=
    smooth_of_reindexed_regular basis10 e (fun a => w.val (𝓑.s a)) hs (fun a => hExtensionSpec11 ▸ hreg a)
  rw [((hSpan F K' basis10).2.2.2.1 hBaseDataProperty), ((hSpan k K 𝓑).2.2.2.1 hClosed), Fintype.card_congr e]

end ArithmeticCore.HankelDeterminantsAndCurves
