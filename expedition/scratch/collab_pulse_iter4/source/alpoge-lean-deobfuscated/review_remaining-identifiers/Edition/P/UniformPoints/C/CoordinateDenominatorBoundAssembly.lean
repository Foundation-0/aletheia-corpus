/- Reading edition
Combines a coordinate denominator bound with supplementary uniform estimates and auxiliary
hypotheses to establish the stated uniform points criterion.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.UniformPoints.C.ComplexEmbeddingFieldTowers

set_option autoImplicit false
namespace UniformPoints2.CoordinateBoundAssembly
open MvPolynomial IntermediateField Set
open Filter hiding map
theorem criterion_of_coordinate_denominators (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hundred_le_lam : UniformBounds2.boundedCommonFieldExtension) (field_embedding_transfer_of_growth : UniformPoints2.blockCoordinatesCharacterize) (lang_field_consequence_of_inputs : UniformPoints2.noGeneralTypeSubfield) (hDenomBound6 : UniformPoints2.AbsoluteValueDegreeRepresentation) (hDescend8 : UniformPoints2.boundedObjectsDescend) (hEncoded : UniformPoints2.chartEventuallyEncoded) : UniformPoints2.segmentOutputExists := by
  intro E R kl m C N s r κ e ξ η f ⟨hXiProp, m0, hIsometryId, hη, hf⟩
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e, κ, ξ, rfl, rfl, rfl, hTensorMap, hNextScale, hPolyCondition⟩ := tow κ e ξ
  obtain ⟨W, χ, η, f, rfl, rfl, hScaledEta, hχ⟩ := exists_generated_field_lifting_expressions φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have cf : ∀ (σ : Type) [Fintype σ] (Q : MvPolynomial σ F), ∀ᶠ n in atTop, IsThetaSystemPolynomial n (Sum.elim (φ ∘ algebraMap F L ∘ κ) (pre (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) n))
      (map (φ.comp (algebraMap F L)) Q) := fun σ _ => ((hDescend8 F L φ _ κ).2 σ).2 _ hNextScale
  have lang : Lang2 Ω E := by_contra fun q => by
    obtain ⟨b, hb⟩ := (field_embedding_transfer_of_growth E Ω ℂ ((φ.comp (algebraMap F L)).comp (algebraMap Ω F)) e).2 hTensorMap q
    obtain ⟨n, n1, hnSpec, hnGe⟩ := (hb.and ((kl.2 b).2.and (eventually_ge_atTop b))).exists
    exact no n (.inr (.inr (.inr ⟨b, hnGe, by omega, by rw [hnSpec]; exact n1⟩)))
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u => (cf _ A).exists.elim fun n c =>
    no n (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c, (eval_map_eq_zero_iff_aeval_eq_zero χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType2 F W := bounded_frame_of_algebraic_generators hDualDerivations hundred_le_lam hScaledEta (fun o => is_algebraic_of_bounded_annihilator_map χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 hIsometryId) ind m0 fun fg D hDeriv o => by_contra fun q => by
      obtain ⟨n, hn⟩ := (hEncoded F W χ _ κ s r η m (f o) _ hScaledEta hNextScale (hDenomBound6 F W fg _ _ D hDeriv inferInstance m m0 _ q)).exists
      subst hχ
      exact no n (.inr (.inl ⟨o, hn⟩))
  have hModelMap : ∀ i j, point2 N (φ ∘ algebraMap F L ∘ κ) (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) i j = φ.comp (algebraMap F L) (point2 N κ (algebraMap Ω F ∘ e) i j) := fun i j => by
    simp only [point2, map_sum, map_mul]
    rfl
  have e1 := fun i => eval_map_eq_zero_iff_aeval_eq_zero (k := F) (φ.comp (algebraMap F L)) (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) _ (hModelMap i)
  have e2 := eval_map_eq_zero_iff_aeval_eq_zero φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) ξ (z := φ ∘ ξ) fun _ => rfl
  have w := lang_field_consequence_of_inputs E Ω F L inferInstance lang (Submodule.span Ω (range κ)) (Submodule.fg_span (finite_range κ)) _ ξ hPolyCondition (fun P p => by
    obtain ⟨n, c⟩ := (cf _ P).exists
    obtain ⟨i, hi⟩ : ∃ i, ¬ aeval (point2 N κ (algebraMap Ω F ∘ e) i) P = 0 := not_forall.1 fun q => no n (.inr (.inr (.inl ⟨_, c, .inr ⟨mt (e2 P).1 p, fun i _ => (e1 i P).2 (q i)⟩⟩)))
    refine ⟨_, fun j => Submodule.sum_mem _ fun l _ => ?_, fun Q q => by_contra fun u => ?_, hi⟩
    · rw [mul_comm, Function.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · obtain ⟨n, c, l⟩ := ((cf _ Q).and (eventually_ge_atTop i)).exists
      exact no n (.inr (.inr (.inl ⟨_, c, .inl ⟨(e2 Q).2 q, i, l, mt (e1 i Q).1 u⟩⟩)))) W gt
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (w.le (f (some ⟨0, hXiProp⟩) / f none).2)
  have : algebraMap F W c = f (some ⟨0, hXiProp⟩) / f none := Subtype.ext hc
  exact ind.transcendental ⟨0, hXiProp⟩ (this ▸ isAlgebraic_algebraMap c : IsAlgebraic F (f (some ⟨0, hXiProp⟩) / f none))
end UniformPoints2.CoordinateBoundAssembly
