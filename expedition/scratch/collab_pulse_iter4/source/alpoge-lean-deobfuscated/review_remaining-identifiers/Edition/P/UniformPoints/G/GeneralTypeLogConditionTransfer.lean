/- Reading edition
Derives the logarithmic condition for a general type field of specified transcendence
degree and combines additional comparison hypotheses into a further implication.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.L.LogConditionAndBoundedRepresentation
import P.UniformPoints.C.ComputableSimultaneousInduction
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.UniformBoundReduction
open IntermediateField GT Set UniformBounds2 UniformBounds2.BoundedRepresentationTransfer
open Coordinates4 (Qbar)
theorem log_condition_of_dimension_bound (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (down2 : UniformBounds2.GeneralTypeDescends) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Algebra Qbar k] {n m : ℕ} (h : UniformPoints2.GeneralTypeLogT n m)
    (interp : FinitenessOverClosure k K) (t : Algebra.trdeg k K = n) (gt : GeneralType2 k K) : HasNonzeroTaggedElement k K m := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, hSpec⟩ := GeneralTypeDescentAndProducts.transportModel Qbar gt.1 interp
  have := charZero_of_algebra Qbar k₁
  exact UniformPoints2.BoundedFieldRepresentations.log_condition_base_change hDualDerivations hDerivationBaseChange derivation_space_properties_proof K₁.val hSpec fr (h k₁ K₁ f₁ hSpec (fr.2.symm.trans t) (down2 k₁ k K K₁ K₁.val f₂ fr gt))
theorem assemble_log_condition_transfer (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (down2 : UniformBounds2.GeneralTypeDescends) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.uniformBoundFromFieldResults := by
  rintro ⟨f, cf, hf⟩
  obtain ⟨c, cc, hc⟩ := exists_computable_uniform_index (H := UniformPoints2.GeneralTypeLogT) (fun d m j hjProp h k K _ _ _ _ _ fg interp t gt => by
    have l := h k K fg interp t gt
    obtain ⟨σ, _, _, z, D, config, -⟩ := id l
    exact ((derivation_space_properties_proof k K config.fg σ z D config m).2.2.2.2.1 l).1 j hjProp) cf hf
  refine ⟨c, cc, fun n => ⟨(hc n).1, fun k K _ _ _ _ interp le gt => ?_⟩⟩
  obtain ⟨d, z, -, -, -, tb, -⟩ := gt.2
  have t : Algebra.trdeg k K = d := tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin d)
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra Qbar F) := by
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := charZero_of_algebra k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := hBaseChange.2 k K gt.1 F
  exact UniformPoints2.BoundedFieldRepresentations.log_condition_descent hDualDerivations hDerivationBaseChange derivation_space_properties_proof j gt.1 interp fr (log_condition_of_dimension_bound hDualDerivations down2 hDerivationBaseChange derivation_space_properties_proof ((hc n).2 d (Nat.cast_le.1 (t.ge.trans le))) (hBaseChange.1 k F L K j gt.1 interp fr).1 (fr.2.trans t)
    (sub k F L K j gt (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 gt.1) (CommonExtensionBounds.isAlgebraic_of_eq_top2 _ fr.1)))
end UniformPoints2.UniformBoundReduction
