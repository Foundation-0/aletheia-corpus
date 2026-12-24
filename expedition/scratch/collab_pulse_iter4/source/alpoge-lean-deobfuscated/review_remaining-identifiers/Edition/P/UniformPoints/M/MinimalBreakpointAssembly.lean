/- Reading edition
Derives a minimal-breakpoint statement from a left-base supplement and a relation
condition by unpacking the field, polynomial and derivation data and choosing a
transcendence basis of suitable size.
-/

import P.UniformPoints.L.LieDomainReductionStatements
import P.AdditionalResults.T.TensorLiftsOfFieldEmbeddings

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationDerivation.V
open Coordinates4 (Qbar)
open UniformBounds2
theorem bounded_field_representations (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.ComputableRelationDegreeForRatios) : UniformPoints2.V.GrowthBasisOverFinitelyGeneratedExtensions := by
  intro wp F _ _ Q hFFg hQ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb coordForm interp gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds2.FieldTensorLift.exists_finite_transcendenceBasis_of_fg hFFg
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra Qbar Ω := ((algebraMap F Ω).comp (algebraMap Qbar F)).toAlgebra
  letI : Algebra Qbar R := ((algebraMap F R).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, l, r, ψ, bi, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (FinitelyGeneratedExtension.trans hFFg hBaseInput) (isTranscendenceBasis_sum_elim hs tb) coordForm interp gt
  have hCardLe : Fintype.card σ ≤ Q := by
    rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hQ
    exact_mod_cast hQ
  refine ⟨m, m0, l, r, ψ, bi, h1, fun Λ _ _ => (h2 Λ).imp fun a h => ⟨h.1, fun L _ _ _ _ ι hIota D' f' O o => ?_⟩⟩
  letI : Algebra Qbar L := ((algebraMap F L).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have g := h.2 L ι hIota
  have hTransBasis : IsTranscendenceBasis Qbar (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (isTranscendenceBasis_sum_elim hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := hDualDerivations Qbar L (FinitelyGeneratedExtension.trans hFFg f'.fg) _ _ hTransBasis
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have hZComp : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel Qbar F L _ _ _ D₁ D' e f₁ (by rw [hZComp]; exact f') ?_).2 O o _ _ _).1 ((g D₁ f₁ O o.dropUnit).mono ((pow_le_pow_left' (ht_le_of_forall_valuation_le (one_le_height7 _ _) fun i => ?_) _).trans
    (pow_le_pow_right' (one_le_height7 _ _) (Nat.mul_le_mul_right _ (by rw [Fintype.card_sum]; omega)))))
  swap
  · show O.valuation (algebraMap Ω L (Sum.elim (algebraMap F Ω ∘ s) t ((Fintype.equivFin _).symm i))) ≤ _
    rcases (Fintype.equivFin (σ ⊕ τ)).symm i with j | j
    · exact ((O.valuation_le_one_iff _).2 (IsScalarTower.algebraMap_apply F Ω L (s j) ▸ o.2 _)).trans (one_le_height7 _ _)
    · simpa using valuation_le_inv_height (algebraMap Ω L ∘ UniformPoints2.V.subst_computed_inputs t) O (Fintype.equivFin τ j)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformPoints2.ValuationDerivation.V
