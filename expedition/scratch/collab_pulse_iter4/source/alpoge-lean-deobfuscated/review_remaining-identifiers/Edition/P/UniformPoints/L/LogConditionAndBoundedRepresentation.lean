/- Reading edition
Transfers the logarithmic condition across suitable field extensions and combines
comparison and tensor span hypotheses to obtain a representation bound quadratic in the
degree parameter.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.AdditionalResults.B.BoundedRepresentationTransfer
import P.UniformPoints.T.TranscendenceDegreeUnderEmbedding
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.BoundedFieldRepresentations
open IntermediateField GT Set UniformBounds2 UniformBounds2.BoundedRepresentationTransfer
open Coordinates4 (Qbar)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [CharZero k]
section
variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] {m : ℕ}

theorem log_condition_base_change (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (j : K →ₐ[k] L) (interp : FinitenessOverClosure k K) (fr : UniformBounds2.GridBoundary F j) (h : HasNonzeroTaggedElement k K m) : HasNonzeroTaggedElement F L m := by
  have := charZero_of_algebra k F
  obtain ⟨σ, _, _, z, D, hCoeffs4, g, hgSpec, hg⟩ := h
  have hTransBasis11 : IsTranscendenceBasis F (j ∘ z) :=
    (FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq j hCoeffs4.tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases j hCoeffs4.tb fr.1)
  obtain ⟨D', hExtendedInput, -⟩ := (hDualDerivations F L (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 hCoeffs4.fg) σ _ hTransBasis11).1
  have r : ∀ a ∈ inWidth D m, j a ∈ inWidth D' m := fun a ha => (hDerivationBaseChange k F L K j interp fr σ z D D' m hCoeffs4 hExtendedInput).ge (Submodule.subset_span ⟨a, ha, rfl⟩)
  have a1 := r g (mem_cubicResidual_iff_tagged2.2 fun O o => (hg O o).mono ((inv_le_one₀ (height_pos z O)).2 (one_le_height7 z O)))
  have a2 := fun i => r (z i * g) (mem_cubicResidual_iff_tagged2.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (height_pos z O)).2 ((valuation_le_inv_height z O i).trans_eq (one_mul _).symm)))
  have hjgNe : j g ≠ 0 := (map_ne_zero j).2 hgSpec
  refine (derivation_space_properties_proof F L hExtendedInput.fg σ _ D' hExtendedInput m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, a1, hjgNe⟩,
    is_algebraic_of_intermediate_field_le (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, a2 i, _, a1, ?_⟩)) hTransBasis11.isAlgebraic_field⟩
  rw [map_mul, mul_div_cancel_right₀ _ hjgNe]
  rfl

theorem log_condition_descent (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (j : K →ₐ[k] L) (f : FinitelyGeneratedExtension k K) (interp : FinitenessOverClosure k K) (fr : UniformBounds2.GridBoundary F j) (h : HasNonzeroTaggedElement F L m) : HasNonzeroTaggedElement k K m := by
  classical
  have := charZero_of_algebra k F
  obtain ⟨σ, _, z, tb⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg f
  have := Fintype.ofFinite σ
  have hTransBasis11 : IsTranscendenceBasis F (j ∘ z) :=
    (FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases j tb fr.1)
  obtain ⟨D, hCoeffs4, -⟩ := (hDualDerivations k K f σ z tb).1
  obtain ⟨D', hExtendedInput, -⟩ := (hDualDerivations F L (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 f) σ _ hTransBasis11).1
  have e := hDerivationBaseChange k F L K j interp fr σ z D D' m hCoeffs4 hExtendedInput
  obtain ⟨n0, al⟩ := (derivation_space_properties_proof F L hExtendedInput.fg σ _ D' hExtendedInput m).2.2.2.1.1 h
  have n1 : inWidth D m ≠ ⊥ := fun b => n0 (by rw [e, b]; simp)
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 n1
  refine (derivation_space_properties_proof k K f σ z D hCoeffs4 m).2.2.2.1.2 ⟨n1, is_algebraic_of_image_and_trdeg_eq (F := F) j _ (is_algebraic_of_intermediate_field_le (adjoin_le_iff.2 ?_) al)
    (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ)) fr.2⟩
  have q : ∀ y ∈ inWidth D' m, y / j u ∈ adjoin F (range (j.comp (adjoin k {a | ∃ g ∈ inWidth D m, ∃ g' ∈ inWidth D m, a = g / g'}).val)) := fun y hy =>
    div_mem_of_mem_span _ (fun c => IntermediateField.algebraMap_mem _ c) (by
      rintro _ ⟨a, ha, rfl⟩
      exact subset_adjoin _ _ (mem_range.2 ⟨⟨a / u, subset_adjoin _ _ (mem_setOf.2 ⟨a, ha, u, hu, rfl⟩)⟩, map_div₀ j a u⟩)) (e.le hy)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [← div_div_div_cancel_right₀ ((map_ne_zero j).2 u0) a b]
  exact div_mem (q a ha) (q b hb)
end

theorem bounded_representation_of_log (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (form_homogeneous_quotient : UniformBounds2.CubicResidualsSpan) [Algebra Qbar k] {n m w : ℕ} (f : FinitelyGeneratedExtension k K) (interp : FinitenessOverClosure k K)
    (t : Algebra.trdeg k K = n) (m0 : 0 < m) (h : HasNonzeroTaggedElement k K m) (hw : (n + 2) * (m + 1) ^ 2 ≤ w) : HasResidualProperty k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, hInterp⟩ := GeneralTypeDescentAndProducts.transportModel Qbar f interp
  have := charZero_of_algebra Qbar k₁
  exact (translateWitt hDualDerivations hBaseChange hDerivationBaseChange derivation_space_properties_proof K₁.val f₂ hInterp fr w).1 (base_proof derivation_space_properties_proof form_homogeneous_quotient f₁ m0 (fr.2.symm.trans t) (log_condition_descent hDualDerivations hDerivationBaseChange derivation_space_properties_proof K₁.val f₂ hInterp fr h)
    ((Nat.le.intro (k := m * m + n * m + n + m + 1) (by ring)).trans hw))

theorem bounded_field_representations (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (form_homogeneous_quotient : UniformBounds2.CubicResidualsSpan) : UniformPoints2.largeWeightRatiosGenerate := by
  intro k K _ _ _ _ fg σ _ _ z D hCoeffs4 interp m m0 lv w hw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra Qbar F) := by
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := charZero_of_algebra k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := hBaseChange.2 k K fg F
  exact cubicResidual_property_of_level derivation_space_properties_proof ((translateWitt hDualDerivations hBaseChange hDerivationBaseChange derivation_space_properties_proof j fg interp fr w).2 (bounded_representation_of_log hDualDerivations hBaseChange hDerivationBaseChange derivation_space_properties_proof form_homogeneous_quotient (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 fg) (hBaseChange.1 k F L K j fg interp fr).1
    (fr.2.trans (hCoeffs4.tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype σ))) m0 (log_condition_base_change hDualDerivations hDerivationBaseChange derivation_space_properties_proof j interp fr lv) hw)) hCoeffs4
end UniformPoints2.BoundedFieldRepresentations
