/- Reading edition
Compares fields through complex embeddings, builds towers of characteristic zero fields
realizing given complex data, and derives a bounded-frame consequence for algebraic
generators with independent ratios.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CoordinateBoundAssembly
open MvPolynomial IntermediateField Set UniformBounds2
open SmoothHypersurfaces2.Vojta (Val HasBoundedRationalExpression HasBoundedAlgebraicRelation)
variable {k K L ι σ μ : Type} [Field k] [Field K] [Field L] [Algebra k K] [Fintype ι] {b : ℕ} {y : ι → L} {t : L}
theorem sub2 (φ : K →+* L) (T : IntermediateField k K) {S : Set L} (h : S ⊆ φ '' T) (a : K) (m : φ a ∈ Subfield.closure S) : a ∈ T := by
  obtain ⟨b, hb, e⟩ := (Subfield.closure_le (t := T.toSubfield.map φ)).2 h m
  exact φ.injective e ▸ hb
theorem val (T : Subfield L) (h : ∀ i, y i ∈ T) (v : Val b y t) : t ∈ T := by
  obtain ⟨P, -, rfl⟩ := v
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => rw [map_add]; exact add_mem a b
  | mul_X p j a => rw [map_mul, aeval_X]; exact mul_mem a (h j)
theorem rational_expression_subfield_membership (T : Subfield L) (h : ∀ i, y i ∈ T) (v : HasBoundedRationalExpression b y t) : t ∈ T := by
  obtain ⟨s, s0, a, b⟩ := v
  rw [← mul_div_cancel_left₀ t s0]
  exact div_mem (val T h b) (val T h a)
theorem is_algebraic_of_bounded_annihilator_map (φ : K →+* L) (h : ∀ i, ∃ c, φ (algebraMap k K c) = y i) {t : K} (v : HasBoundedAlgebraicRelation b y (φ t)) : IsAlgebraic k t := by
  obtain ⟨a, a0, v, e⟩ := v
  choose c hc using fun l => val (φ.comp (algebraMap k K)).fieldRange h (v l)
  obtain rfl : a = fun l => φ (algebraMap k K (c l)) := (funext hc).symm
  refine ⟨∑ l : Fin b, Polynomial.monomial l (c l), fun q => a0 (funext fun l => ?_), φ.injective (by simpa [Polynomial.aeval_monomial] using e)⟩
  simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (·.coeff l) q
theorem eval_map_eq_zero_iff_aeval_eq_zero (φ : K →+* L) {ψ : k →+* L} (h : ∀ c, ψ c = φ (algebraMap k K c)) (x : σ → K) {z : σ → L} (e : ∀ i, z i = φ (x i)) (Q : MvPolynomial σ k) : eval z (map ψ Q) = 0 ↔ aeval x Q = 0 := by
  rw [← _root_.map_eq_zero φ, map_aeval, eval_map, coe_eval₂Hom, show ψ = φ.comp (algebraMap k K) from RingHom.ext h, funext e]
theorem top (x : σ → K) : adjoin k (range fun i => (⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (range x))) = ⊤ := map_injective (adjoin k (range x)).val (by
  rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl)
theorem tow (κ : σ → ℂ) (e : ℕ → ℂ) (ξ : μ → ℂ) : ∃ (Ω F L : Type) (_ : Field Ω) (_ : Field F) (_ : Field L) (_ : CharZero Ω) (_ : CharZero F) (_ : Algebra Ω F) (_ : Algebra F L) (_ : Algebra Ω L)
    (_ : IsScalarTower Ω F L) (_ : IsAlgClosed F) (φ : L →+* ℂ) (e' : ℕ → Ω) (κ' : σ → F) (compositeMap : μ → L), φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e' = e ∧ φ ∘ algebraMap F L ∘ κ' = κ ∧ φ ∘ compositeMap = ξ ∧
      adjoin ℚ (range e') = ⊤ ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ' ∪ range (algebraMap Ω F ∘ e'))) F ∧ adjoin F (range compositeMap) = ⊤ := by
  let Q := Subfield.closure (range κ ∪ range e)
  let F := algebraicClosure Q ℂ
  have m : ∀ a ∈ Q, a ∈ F := fun a h => F.algebraMap_mem ⟨a, h⟩
  let j : Subfield.closure (range e) →+* F := (algebraMap Q F).comp (Subfield.inclusion (Subfield.closure_mono subset_union_right))
  let _a := j.toAlgebra
  let _b := ((algebraMap F (adjoin F (range ξ))).comp j).toAlgebra
  refine ⟨Subfield.closure (range e), F, adjoin F (range ξ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j.toAlgebra, inferInstance, _b,
    .of_algebraMap_eq fun _ => rfl, (algebraicClosure.isAlgClosure Q ℂ).isAlgClosed, (adjoin F (range ξ)).val, fun i => ⟨e i, Subfield.subset_closure ⟨i, rfl⟩⟩,
    fun i => ⟨κ i, m _ (Subfield.subset_closure (.inl ⟨i, rfl⟩))⟩, _, rfl, rfl, rfl, top_unique fun a _ => sub2 (Subfield.subtype _) _ ?_ a a.2, ⟨fun a => ?_⟩, top ξ⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin _ _ ⟨i, rfl⟩, rfl⟩
  · refine IsAlgebraic.ringHom_of_comp_eq ((algebraMap Q F).codRestrict _ fun c => sub2 (F.val : F →+* ℂ) _ ?_ _ c.2) (RingHom.id F)
      (Algebra.IsAlgebraic.isAlgebraic a) (RingHom.injective _) rfl
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [⟨_, subset_adjoin _ _ (.inl ⟨i, rfl⟩), rfl⟩, ⟨_, subset_adjoin _ _ (.inr ⟨i, rfl⟩), rfl⟩]
theorem exists_generated_field_lifting_expressions [Fintype σ] [Fintype μ] {ν : Type} (φ : K →+* L) (κ : ι → k) (ξ : μ → K) {η : σ → L} {f : ν → L} (h : ∀ o, HasBoundedRationalExpression b (Sum.elim (φ ∘ algebraMap k K ∘ κ) (φ ∘ ξ)) (η o))
    (h' : ∀ o, HasBoundedRationalExpression b (Sum.elim (φ ∘ algebraMap k K ∘ κ) η) (f o)) : ∃ (W : IntermediateField k K) (χ : W →+* L) (η' : σ → W) (f' : ν → W), χ ∘ η' = η ∧ χ ∘ f' = f ∧ adjoin k (range η') = ⊤ ∧
      χ = φ.comp (algebraMap W K) := by
  choose x hx using fun o => rational_expression_subfield_membership φ.fieldRange (Sum.forall.2 ⟨fun i => ⟨_, rfl⟩, fun i => ⟨_, rfl⟩⟩) (h o)
  obtain rfl : η = φ ∘ x := (funext hx).symm
  choose g hg using fun o => rational_expression_subfield_membership (φ.comp (algebraMap (adjoin k (range x)) K)).fieldRange (Sum.forall.2 ⟨fun i => ⟨algebraMap k _ (κ i), rfl⟩, fun i => ⟨⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩, rfl⟩⟩) (h' o)
  exact ⟨_, _, _, g, rfl, funext hg, top x, rfl⟩
theorem bounded_frame_of_algebraic_generators [CharZero k] [Fintype σ] (hDualDerivations : DualDerivationsAndJacobianChange) (hundred_le_lam : boundedCommonFieldExtension) {r m : ℕ} {η : σ ⊕ Fin r → K} (htPos2 : adjoin k (range η) = ⊤) (a : ∀ o, IsAlgebraic (adjoin k (range (η ∘ .inr))) (η o))
    {f : Option (Fin r) → K} (hNoneNe : f none ≠ 0) (ind : AlgebraicIndependent k fun i => f (some i) / f none) (m0 : 0 < m)
    (hOrdBound2 : FinitelyGeneratedExtension k K → ∀ D, TranscendenceBasisWithDualDerivations (k := k) (η ∘ .inr) D → ∀ o, TaggedIndex D m (fun _ => 1) (f o)) : GT.GeneralType2 k K := by
  have fg : FinitelyGeneratedExtension k K := by rw [FinitelyGeneratedExtension, ← htPos2]; exact fg_adjoin_of_finite (finite_range η)
  have a' : Algebra.IsAlgebraic (adjoin k (range (η ∘ .inr))) K := ⟨fun x => mem_algebraicClosure_iff.1
    ((htPos2.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun o => mem_algebraicClosure_iff.2 (a o)) : _ ≤ (algebraicClosure (adjoin k (range (η ∘ .inr))) K).restrictScalars k)) trivial)⟩
  have := isAlgebraic_adjoin_iff_top.1 a'
  have tb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k (η ∘ .inr) ind.cardinalMk_le_trdeg
  obtain ⟨D, hDProp, -⟩ := (hDualDerivations k K fg _ _ tb).1
  refine (hundred_le_lam k K fg _ _ D hDProp _ fun i => f (some i) / f none).2 (ind.isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge).isAlgebraic_field m m0 _ hNoneNe fun O o => ?_
  obtain ⟨β, m, hBetaProp, e⟩ := exists_mem_valuation_eq_height (fun i => f (some i) / f none) O
  obtain ⟨i, hi⟩ : ∃ i, f none = β⁻¹ * f i := by
    obtain rfl | ⟨i, rfl⟩ := m
    · exact ⟨none, by simp⟩
    · exact ⟨some i, by rw [inv_div, div_mul_cancel₀ _ (div_ne_zero_iff.1 hBetaProp).1]⟩
  have := (hOrdBound2 fg D hDProp i O o).smul (g' := β⁻¹) le_rfl
  rwa [← hi, mul_one, map_inv₀, e] at this
end UniformPoints2.CoordinateBoundAssembly
