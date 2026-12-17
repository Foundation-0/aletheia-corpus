/- Reading edition
Defines bounded representations by derivation coordinates whose cubic residual ratios
generate the field, proves existence for large weights, transfers them along base change,
and assembles a general position bound.
-/

import P.AdditionalResults.B.BoxFiltrationsAndUniformLogExponents
import P.AdditionalResults.R.RegularityViaValuationJacobians
import P.AdditionalResults.L.LinearlyDisjointBaseChangeDescent
import P.AdditionalResults.G.GeneralTypeFullFamilyAssembly
import P.AdditionalResults.R.RatioGenerationFromDominantElements

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.BoundedRepresentationTransfer
open IntermediateField GT Set
open Coordinates4 (Qbar)
variable {k F K L σ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k K] [Fintype σ] [DecidableEq σ]

variable (k K) in
def HasResidualProperty (w : ℕ) : Prop := ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (z : σ → K) (D : _), TranscendenceBasisWithDualDerivations (k := k) z D ∧ RatiosGenerate k (inWidth D w : Set K)

theorem mem_cubicResidual_iff_tagged2 {D : σ → Derivation k K K} {m : ℕ} {g : K} : g ∈ inWidth D m ↔ TaggedIndex D m (fun _ => 1) g := by simp only [inWidth, mem_weightedDerivationSpace_iff]

variable [CharZero k]

theorem cubicResidual_property_of_level (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) {w : ℕ} (h : HasResidualProperty k K w) {z : σ → K} {D : σ → Derivation k K K} (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) : RatiosGenerate k (inWidth D w : Set K) := by
  obtain ⟨σ', _, _, z', D', hExtendedInput, a⟩ := h
  obtain ⟨c, c0, hc⟩ := (derivation_space_properties_proof k K hCoeffs4.fg σ' z' D' hExtendedInput w).2.2.1 σ z D hCoeffs4
  exact adjoin_ratios_eq_top_of_scaled (pow_ne_zero w c0) (fun g p => (hc w g).1 p) a

theorem base_proof (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (form_homogeneous_quotient : UniformBounds2.CubicResidualsSpan) [Algebra Qbar k] (f : FinitelyGeneratedExtension Qbar k) {n m w : ℕ} (m0 : 0 < m) (t : Algebra.trdeg k K = n)
    (h : HasNonzeroTaggedElement k K m) (hw : (n + 1) * m + 1 + m + m * ((n + 1) * m + 1) ≤ w) : HasResidualProperty k K w := by
  obtain ⟨σ, _, _, z, D, hCoeffs4, g, hgDef, hg⟩ := h
  have c : Fintype.card σ = n := by
    have e := hCoeffs4.tb.cardinalMk_eq_trdeg.trans t
    rw [Cardinal.mk_fintype] at e
    exact_mod_cast e
  have sp := form_homogeneous_quotient k K hCoeffs4.fg σ z D hCoeffs4 f m g hgDef hg
  rw [c] at sp
  exact ⟨σ, _, _, z, D, hCoeffs4, adjoin_ratios_eq_top3 (inWidth D) (mem_cubicResidual_iff_tagged2.2 fun O _ => heightConductorBound_zero_iff.2 (map_one _).le)
    (fun a => (derivation_space_properties_proof k K hCoeffs4.fg σ z D hCoeffs4 a).2.1) z m0 hgDef
    (mem_cubicResidual_iff_tagged2.2 fun O o => (hg O o).mono ((inv_le_one₀ (height_pos z O)).2 (one_le_height7 z O)))
    (fun i => mem_cubicResidual_iff_tagged2.2 fun O o => (hg O o).smul ((mul_inv_le_iff₀ (height_pos z O)).2 ((valuation_le_inv_height z O i).trans_eq (one_mul _).symm))) sp hw⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem translateWitt (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) (j : K →ₐ[k] L) (f : FinitelyGeneratedExtension k K) (interp : FinitenessOverClosure k K)
    (fr : GridBoundary F j) (w : ℕ) : HasResidualProperty k K w ↔ HasResidualProperty F L w := by
  classical
  have := charZero_of_algebra k F
  obtain ⟨σ, _, z, tb⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg f
  have := Fintype.ofFinite σ
  have hTrBasis : IsTranscendenceBasis F (j ∘ z) :=
    (FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq j tb fr.1 fr.2).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases j tb fr.1)
  obtain ⟨D, hCoeffs4, -⟩ := (hDualDerivations k K f σ z tb).1
  obtain ⟨D', hExtendedInput, -⟩ := (hDualDerivations F L (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 f) σ _ hTrBasis).1
  have e := hDerivationBaseChange k F L K j interp fr σ z D D' w hCoeffs4 hExtendedInput
  refine ⟨fun h => ⟨σ, inferInstance, inferInstance, _, D', hExtendedInput, ?_⟩,
    fun h => ⟨σ, inferInstance, inferInstance, z, D, hCoeffs4, dropUnit j (hBaseChange.1 k F L K j f interp fr).2.1 ?_⟩⟩
  · rw [e]
    exact up j fr.1 (cubicResidual_property_of_level derivation_space_properties_proof h hCoeffs4)
  · rw [← e]
    exact cubicResidual_property_of_level derivation_space_properties_proof h hExtendedInput

theorem mid (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (down2 : UniformBounds2.GeneralTypeDescends) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) [Algebra Qbar k] {n w : ℕ}
    (h : ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra Qbar k], FinitelyGeneratedExtension Qbar k → FinitenessOverClosure k K →
      Algebra.trdeg k K = n → GeneralType2 k K → HasResidualProperty k K w) (interp : FinitenessOverClosure k K) (t : Algebra.trdeg k K = n)
    (gt : GeneralType2 k K) : HasResidualProperty k K w := by
  obtain ⟨k₁, K₁, fr, f₁, f₂, hSpec⟩ := GeneralTypeDescentAndProducts.transportModel Qbar gt.1 interp
  have := charZero_of_algebra Qbar k₁
  exact (translateWitt hDualDerivations hBaseChange hDerivationBaseChange derivation_space_properties_proof K₁.val f₂ hSpec fr w).1 (h k₁ K₁ f₁ hSpec (fr.2.symm.trans t) (down2 k₁ k K K₁ K₁.val f₂ fr gt))

theorem hAuxBound6 : UniformBounds2.GeneralPositionBoundAssembly := by
  intro left_supplement_of_base sub down2 toTensor2 _ lower_comparison_of_hypotheses derivation_space_properties_proof _ form_homogeneous_quotient hm0 n
  obtain ⟨m, m0, hm⟩ := hm0 n
  refine ⟨(n + 1) * m + 1 + m + m * ((n + 1) * m + 1), fun w hw k K _ _ _ _ z D interp gt tb du => ?_⟩
  have hCoeffs4 : TranscendenceBasisWithDualDerivations z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra Qbar F) := by
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance,
      ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := charZero_of_algebra k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := toTensor2.2 k K gt.1 F
  have g := cubicResidual_property_of_level derivation_space_properties_proof ((translateWitt left_supplement_of_base toTensor2 lower_comparison_of_hypotheses derivation_space_properties_proof j gt.1 interp fr w).2 (mid left_supplement_of_base down2 toTensor2 lower_comparison_of_hypotheses derivation_space_properties_proof (n := n)
    (fun k K _ _ _ _ _ f interp t gt => base_proof derivation_space_properties_proof form_homogeneous_quotient f m0 t (hm k K f interp t gt) hw) (toTensor2.1 k F L K j gt.1 interp fr).1
    (fr.2.trans (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)))
    (sub k F L K j gt (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 gt.1) (CommonExtensionBounds.isAlgebraic_of_eq_top2 _ fr.1)))) hCoeffs4
  have rr : ∀ g, g ∈ inWidth D w → Regular2 D w g := fun g h => (CommonExtensionBounds.regular_iff_valuation_jacobian D w g).2 fun O o =>
    (mem_cubicResidual_iff_tagged2.1 h O o).imp fun _ hu => ⟨hu.1, hu.2.trans_eq (one_mul _)⟩
  refine top_unique (g.ge.trans (adjoin.mono _ _ _ ?_))
  rintro _ ⟨a, p, b, q, rfl⟩
  exact ⟨a, b, rr a p, rr b q, rfl⟩

end UniformBounds2.BoundedRepresentationTransfer
