/- Reading edition
Combines analytic frame coordinates with bounded seminorm kernel generators to deduce the
stated general-type conclusion in positive characteristic settings.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.T.TensorLiftsOfFieldEmbeddings

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.HeightConductorEstimates
open Coordinates4 (Qbar)
theorem general_type_from_cartier_bounds (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (rel : UniformBounds2.BoundedSeminormKernelGenerators) : UniformBounds2.QBarCriterionTransfers := by
  intro wp F _ _ fF Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D hBaseInput tb coordForm interp gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds2.FieldTensorLift.exists_finite_transcendenceBasis_of_fg fF
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra Qbar Ω := ((algebraMap F Ω).comp (algebraMap Qbar F)).toAlgebra
  letI : Algebra Qbar R := ((algebraMap F R).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (FinitelyGeneratedExtension.trans fF hBaseInput) (isTranscendenceBasis_sum_elim hs tb) coordForm interp gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun n L _ _ _ _ ι hIndexMem => ?_⟩
  letI : Algebra Qbar L := ((algebraMap F L).comp (algebraMap Qbar F)).toAlgebra
  haveI : IsScalarTower Qbar F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower Qbar Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  obtain ⟨a, g, ne⟩ := h2 n L ι hIndexMem
  refine ⟨a, fun D' f' O o => ?_, ne⟩
  have hTransBasis : IsTranscendenceBasis Qbar (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (isTranscendenceBasis_sum_elim hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ (Fin n × κ))
    convert this using 1
    ext ((i | i) | i)
    · exact (IsScalarTower.algebraMap_apply F Ω L _).symm
    · rfl
    · rfl
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := hDualDerivations Qbar L (FinitelyGeneratedExtension.trans fF f'.fg) _ _ hTransBasis
  let e : τ ⊕ Fin n × κ ↪ (σ ⊕ τ) ⊕ Fin n × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have hZComp : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel Qbar F L _ _ _ D₁ D' e f₁ (by rw [hZComp]; exact f') ?_).2 O o _ _ _).1 (g D₁ f₁ O o.dropUnit)
  rintro ((i | i) | i) hi
  · exact ⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩
  · exact (hi ⟨.inl i, rfl⟩).elim
  · exact (hi ⟨.inr i, rfl⟩).elim
end UniformBounds2.HeightConductorEstimates
