/- Reading edition
Uses inverse height control of a nonzero power to prove that sections of the next degree
span the field over the coordinate field, then derives large-degree generation.
-/

import P.UniformPoints.W.WeightedSectionProductsAndGrowth
import P.AdditionalResults.I.IntegralReductionOfMonomials
import P.AdditionalResults.R.RatioGenerationFromDominantElements
import P.AdditionalResults.C.CeilingDivisionAndUniformizers
set_option autoImplicit false

namespace UniformPoints2.GradedSectionGrowth.C
open IntermediateField GT BoundContext DerivationHeights.Frame2.J Submodule Set Filter UniformBounds2 UniformBounds2.ReductionMonomialBounds
open UniformBounds2.ResidueReductionTransfer (hFlatRep)
open Coordinates4 (Qbar)

theorem span_control_succ_eq_top (lim : UniformBounds2.ExistsGrowthSubmodule) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (level2 : UniformBounds2.uniformGeneralTypeBound) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) {k K σ : Type} [Field k] [CharZero k] [Field K]
    [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : TranscendenceBasisWithDualDerivations z D) [Algebra Qbar k]
    (hFieldEmbeds : FinitelyGeneratedExtension Qbar k) {μ : ValuationSubring K → ℕ} {m : ℕ} {g : K} (hgNeZero : g ≠ 0)
    (hFiltration10 : AdaptedHeightBound D μ m (fun O => (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (g ^ (Fintype.card σ + 1))) :
    span (adjoin k (range z)) {x | AdaptedHeightBound D μ (m + 1) (fun _ => 1) x} = ⊤ := by
  have hFinGen5 := f.fg
  classical
  let _ : Algebra Qbar K := ((algebraMap k K).comp (algebraMap Qbar k)).toAlgebra
  have : IsScalarTower Qbar k K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨τ, _, t, hTrBasis⟩ := vertexProduct hFieldEmbeds
  obtain ⟨hFinGenAdj, hAdjoinTrBasis⟩ := UniformBounds2.ReductionMonomialBounds.sub2 f.tb
  have := f.fin
  have : IsScalarTower Qbar (adjoin k (range z)) K := .of_algebraMap_eq fun _ => rfl
  have hFinGenAdjoin : FinitelyGeneratedExtension Qbar (adjoin k (range z)) := FinitelyGeneratedExtension.trans hFieldEmbeds hFinGenAdj
  have fK' : FinitelyGeneratedExtension Qbar K := FinitelyGeneratedExtension.trans hFieldEmbeds hFinGen5
  have := hFlatRep hFinGenAdjoin
  have := hFlatRep fK'
  obtain ⟨Z, hTrBasis2, hInlEq, hInrSpec⟩ : ∃ Z : τ ⊕ σ → adjoin k (range z), IsTranscendenceBasis Qbar Z ∧ (∀ i, algebraMap _ K (Z (.inl i)) = algebraMap k K (t i)) ∧
      (algebraMap _ K ∘ Z) ∘ Function.Embedding.inr = z := ⟨_, isTranscendenceBasis_sum_elim hTrBasis hAdjoinTrBasis, fun _ => rfl, rfl⟩
  obtain ⟨D₀, f₀, -⟩ := (hDualDerivations Qbar _ hFinGenAdjoin _ Z hTrBasis2).1
  obtain ⟨D₁, f₁, -⟩ := (hDualDerivations Qbar K fK' _ (algebraMap _ K ∘ Z) (by
    rw [show algebraMap _ K ∘ Z = Sum.elim (algebraMap k K ∘ t) z from funext (Sum.forall.2 ⟨hInlEq, congrFun hInrSpec⟩)]
    exact isTranscendenceBasis_sum_elim hTrBasis f.tb)).1
  have r := (rel Qbar k K _ σ _ D₁ D Function.Embedding.inr f₁ (by rw [hInrSpec]; exact f) (Sum.forall.2 ⟨fun i _ => ⟨_, (hInlEq i).symm⟩, fun i n => (n ⟨i, rfl⟩).elim⟩)).2
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) (adjoin k (range z)) K) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  obtain ⟨d, d0, l, hl⟩ := level2 k K σ _ z b fun i => f.tb.isAlgebraic_field.isAlgebraic _
  obtain ⟨W, red⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  obtain ⟨M, hSmulFixed, hMSpec, -, lm⟩ := lim W red K _ (algebraMap _ K ∘ Z) (l + 1) 1 (span Qbar (range fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    (g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i)) _ l.succ_pos (fg_span (finite_range _))
      (fg_span_singleton (g ^ (Fintype.card σ + 1))) D₁ f₁
  refine top_le_iff.1 ((family_congr red f₀ f₁ (span_scaled_basis_eq_top b d0) (pow_ne_zero _ hgNeZero) l.succ_pos hSmulFixed hMSpec (mem_span_singleton_self _)
    fun α a o => subset_span ⟨(fun i => ⟨α i, Nat.lt_succ_of_le (a i)⟩, o), rfl⟩).ge.trans (span_mono fun x hMax2 => fun O o π u => ?_))
  have o' : IsDiscreteValuationRingOver Qbar O := o.dropUnit
  have h1 := one_le_height7 z O
  have p0 : ∀ e : ℕ, 0 < O.valuation π ^ e := fun e => pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 u.1)) e
  have le : m - m ⌈/⌉ μ O ≤ m + 1 - (m + 1) ⌈/⌉ μ O := by
    have := UniformBounds2.ComputablePointCovers.ceilDiv_add_le m 1 (μ O)
    have := UniformBounds2.ComputablePointCovers.ceilDiv_le_self 1 (μ O)
    omega
  generalize m + 1 - (m + 1) ⌈/⌉ μ O = e at le ⊢
  have w := ((r O o _ _ _).2 (hFiltration10 O o π u)).smul (g' := (π ^ (m - m ⌈/⌉ μ O))⁻¹)
    (γ' := O.valuation (π ^ e)⁻¹ * (ht z O)⁻¹ ^ (Fintype.card σ + 1)) (mul_le_mul' (by
      rw [map_inv₀, map_inv₀, map_pow, map_pow]
      exact inv_anti₀ (p0 e) (pow_le_pow_of_le_one zero_le u.2.1.le le)) le_rfl)
  rw [mul_comm (_ : K)⁻¹, mul_inv_cancel_right₀ (pow_ne_zero _ u.1)] at w
  have hPiPowInvNeZero : (π ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ u.1)
  have hG := (span_le (p := boundedSubmodule2 D₁ ((l + 1) * m) (O.valuation (π ^ e)⁻¹ ^ (l + 1) * (ht z O)⁻¹) Qbar o'.2)).2 (range_subset_iff.2 fun q : (τ ⊕ σ → Fin (l + 2)) × Option (Fin n) =>
    show HasLogJacobianValuationBound D₁ O _ ((g ^ (Fintype.card σ + 1)) ^ (l + 1) * (∏ i, algebraMap _ K (Z i) ^ (q.1 i).1) * q.2.elim 1 fun i => d * b i) _ by
      rw [mul_assoc, mul_comm (_ ^ (l + 1))]
      refine (w.pow (l + 1)).smul ?_
      rw [mul_pow, mul_left_comm]
      generalize O.valuation (π ^ e)⁻¹ = B
      simp only [map_mul, map_prod, map_pow]
      refine mul_le_mul' le_rfl (prod_pow_mul_inv_pow_le_inv h1 (Z := fun i => O.valuation (algebraMap _ K (Z i))) (fun i => (congrArg _ (hInlEq i)).trans_le ((O.valuation_le_one_iff _).2 (o.2 _)))
        (fun i => (congrArg _ (congrFun hInrSpec i)).trans_le (valuation_le_inv_height z O i)) ?_ fun i => Nat.le_of_lt_succ (q.1 i).2)
      rcases q.2 with _ | i
      · exact (map_one _).trans_le (one_le_pow₀ h1)
      · exact ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (valuation_le_inv_height b O i))).trans (hl O o.2))
  rw [mul_comm x]
  refine (r O o _ _ _).1 ((lm O o' m _ hPiPowInvNeZero ?_ x hMax2).smul (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ u.1), map_one]))
  rw [pow_one, one_mul]
  rcases h1.lt_or_eq with h | h
  · exact .inl ⟨_, mul_lt_of_lt_one_right (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 hPiPowInvNeZero)) _) (inv_lt_one_of_one_lt₀ h), fun y q => hG q⟩
  refine .inr ⟨fun y q => HasLogJacobianValuationBound.mono (hG q) (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ h1)), fun y q =>
    (span_le (p := boundedSubmodule2 D₁ _ _ Qbar o'.2)).2 (singleton_subset_iff.2 ?_) q⟩
  have u' : HasLogJacobianValuationBound D O 1 1 1 := ⟨z, fun i => (O.valuation_le_one_iff _).1 ((valuation_le_inv_height z O i).trans h.ge), by
    rw [show map_log_jacobian_det D z = 1 from (congrArg Matrix.det (Matrix.ext fun a c => (f.dual a c).trans Matrix.one_apply.symm)).trans Matrix.det_one]
    simp⟩
  have v := w.mul ((r O o _ _ _).2 u')
  rw [mul_one, mul_one, ← h, inv_one, one_pow, mul_one] at v
  exact v

theorem large_degree_section_generation (lim : UniformBounds2.ExistsGrowthSubmodule) (rel : UniformBounds2.BoundedSeminormKernelGenerators) (level2 : UniformBounds2.uniformGeneralTypeBound) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) : UniformPoints2.C.LargeDegreeSectionGeneration := by
  rintro k K _ _ _ _ hFinGen5 σ _ _ z D f _ μ l hFieldEmbeds _ ⟨relativeMass, y, g, ty, n, hg⟩ m hm
  obtain ⟨r, -, ch⟩ := weighted_section_properties k K hFinGen5 σ z D f
  obtain ⟨D', f', -⟩ := (hDualDerivations k K hFinGen5 σ y ty).1
  obtain ⟨c, c0, hc⟩ := ch k σ y D' f'
  have eq : ∀ a w x, AdaptedHeightBound D' μ a w (x * c ^ a) ↔ AdaptedHeightBound D μ a w x := fun a w x =>
    forall₂_congr fun O o => forall₂_congr fun π _ => by rw [mul_right_comm, hc O o]
  have sp := span_control_succ_eq_top lim rel level2 hDualDerivations f' hFieldEmbeds (mul_ne_zero n (pow_ne_zero l c0))
    (control_pow control_assignment_properties_proof f' ((eq _ _ _).2 (low fun a q => ((r μ l).1 _).1 (hg a q))) _)
  rw [mul_comm l] at sp
  refine UniformBounds2.BoundedRepresentationTransfer.adjoin_ratios_eq_top3 (UniformPoints2.C.weightedSections D μ) (((r μ 0).1 _).2 C.hStepAux5) (weighted_sections_mul_le weighted_section_properties control_assignment_properties_proof f μ) y (c := Fintype.card σ + 1) relativeMass n
    (mul_one g ▸ hg 1 (.inl rfl)) (fun i => mul_comm g _ ▸ hg _ (.inr ⟨i, rfl⟩)) (top_le_iff.1 fun x _ => ?_)
    (le_trans (by nlinarith [Nat.zero_le (Fintype.card σ * l), Nat.zero_le (l * l)]) hm)
  have q := pow_ne_zero ((Fintype.card σ + 1) * l + 1) c0
  rw [← mul_inv_cancel_right₀ q x]
  have le : span (adjoin k (range y)) {x | AdaptedHeightBound D' μ ((Fintype.card σ + 1) * l + 1) (fun _ => 1) x} ≤
      (span (adjoin k (range y)) (UniformPoints2.C.weightedSections D μ ((Fintype.card σ + 1) * l + 1) : Set K)).comap
        (LinearMap.mulRight (adjoin k (range y)) (c ^ ((Fintype.card σ + 1) * l + 1))⁻¹) := span_le.2 fun a s =>
    Submodule.mem_comap.2 (subset_span (((r μ _).1 (a * _)).2 ((eq _ _ _).1 ((inv_mul_cancel_right₀ q a).symm ▸ s))))
  exact Submodule.mem_comap.1 (le (sp.ge (Submodule.mem_top (x := x * c ^ ((Fintype.card σ + 1) * l + 1)))))

end UniformPoints2.GradedSectionGrowth.C
