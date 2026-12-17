/- Reading edition
Assume μ is generically one and K is algebraic over the field of controlled
ratios at some level w. The ratios at every level m ≥ 2^(2^(n+12)) then generate
K. The proof reduces to weighted sections with positive multiplicities.
-/

import P.UniformPoints.W.WeightedSectionBoundsByDimension
import P.AdditionalResults.B.BoundedRepresentationTransfer
import P.UniformPoints.F.FiltrationAuxiliaryFacts
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.DerivationFiltration.C
open IntermediateField Set UniformBounds2 UniformPoints2.C
open Coordinates4 (Qbar)
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n w m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {μ : ValuationSubring K → ℕ}

theorem ratios_generate_mono {U V : Set K} (h : U ⊆ V) (a : RatiosGenerate k U) : RatiosGenerate k V := BoundedRepresentationTransfer.adjoin_ratios_eq_top_of_scaled one_ne_zero (fun g q => (one_mul g).symm ▸ h q) a

theorem mid (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (uniform_bound_of_analytic_frame_estimates : UniformPoints2.C.WeightedSectionTransfer) (all : UniformPoints2.C.DoubleExponentialBasisBound) (large_degree_section_generation : UniformPoints2.C.LargeDegreeSectionGeneration) [Algebra Qbar k] (hDualDeriv : TranscendenceBasisWithDualDerivations z D) (interp : FinitenessOverClosure k K) (p : ∀ O, 0 < μ O)
    (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : RatiosGenerate k (weightedSections D μ m : Set K) := by
  obtain ⟨w0, y, g, ty, hStepAux5, h⟩ := lw
  obtain ⟨k₁, K₁, A, fr, f₁, f₂, hFieldSpec⟩ := transportModel Qbar hDualDeriv.fg interp (((finite_range z).union (finite_range y)).insert g)
  have := charZero_of_algebra Qbar k₁
  obtain ⟨z₁, rfl⟩ : ∃ z₁ : Fin n → K₁, K₁.val ∘ z₁ = z := ⟨fun i => ⟨z i, A _ (.inr (.inl ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : Fin n → K₁, K₁.val ∘ y₁ = y := ⟨fun i => ⟨y i, A _ (.inr (.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : K₁, K₁.val g₁ = g := ⟨⟨g, A _ (.inl rfl)⟩, rfl⟩
  obtain ⟨D₁, hDOne4, -⟩ := (hDualDerivations k₁ K₁ f₂ (Fin n) z₁ ((isTranscendenceBasis_iff_comp fr z₁).2 hDualDeriv.tb)).1
  obtain ⟨b, hbNone, hbSome⟩ : ∃ b : Option (Fin n) → K₁, b none = g₁ * 1 ∧ ∀ i, b (some i) = g₁ * y₁ i := ⟨fun o => g₁ * o.elim 1 y₁, rfl, fun _ => rfl⟩
  obtain ⟨kl, up⟩ := (uniform_bound_of_analytic_frame_estimates k₁ k K K₁ K₁.val hFieldSpec fr (Fin n) z₁ D₁ D hDOne4 hDualDeriv).2 _ b μ w w0 p (by
    rintro (_ | i)
    · rw [hbNone, map_mul, map_one]
      exact h 1 (.inl rfl)
    · rw [hbSome, map_mul]
      exact h _ (.inr ⟨i, rfl⟩))
  obtain ⟨bounds_pull, mem⟩ := (weighted_section_properties k₁ K₁ f₂ (Fin n) z₁ D₁ hDOne4).2.1 _ b w w0
  have p₁ : ∀ O, 0 < hMeasB D₁ w b O := fun O => one_pos.trans_le (le_max_left _ _)
  obtain ⟨l, hlSpec, hlSpec3⟩ := all n k₁ K₁ f₂ (Fin n) z₁ D₁ hDOne4 _ w f₁ False.elim (Fintype.card_fin n) p₁ bounds_pull ⟨w0, y₁, g₁, (isTranscendenceBasis_iff_comp fr y₁).2 ty, fun e => hStepAux5 (by rw [e, map_zero]), by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hbNone ▸ mem kl none
    · exact hbSome i ▸ mem kl (some i)⟩
  refine ratios_generate_mono (Submodule.span_le.2 ?_) (BoundedRepresentationTransfer.up K₁.val fr.1 (large_degree_section_generation k₁ K₁ f₂ (Fin n) z₁ D₁ hDOne4 _ l f₁ p₁ hlSpec3 m (by rw [Fintype.card_fin]; exact mul_sq_le_of_two_pow_two_pow_le n _ m l rfl hlSpec hm)))
  rintro _ ⟨a, q, rfl⟩
  exact up m a q

theorem top (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (uniform_bound_of_analytic_frame_estimates : UniformPoints2.C.WeightedSectionTransfer) (all : UniformPoints2.C.DoubleExponentialBasisBound) (large_degree_section_generation : UniformPoints2.C.LargeDegreeSectionGeneration) (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) (interp : FinitenessOverClosure k K) (p : ∀ O, 0 < μ O)
    (bounds_pull : GenericMultiplicityOne k μ) (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : RatiosGenerate k (weightedSections D μ m : Set K) := by
  obtain ⟨w0, y, G, ty, hGNeZero, hG⟩ := lw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra Qbar F) := by
    have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨(IsAlgClosed.lift : Qbar →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := charZero_of_algebra k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := hBaseChange.2 k K hCoeffs4.fg F
  obtain ⟨D', hDExt, -⟩ := (hDualDerivations F L (CommonExtensionBounds.fg_top_of_generating_embedding j fr.1 hCoeffs4.fg) (Fin n) _ ((isTranscendenceBasis_iff_comp fr z).1 hCoeffs4.tb)).1
  obtain ⟨ν, p', u⟩ : ∃ ν : ValuationSubring L → ℕ, (∀ O, 0 < ν O) ∧ ∀ m, weightedSections D' ν m = Submodule.span F (j '' weightedSections D μ m) :=
    ⟨pull μ j.toRingHom, fun O => by
      unfold pull
      split_ifs
      exacts [one_pos, p _], fun m => (uniform_bound_of_analytic_frame_estimates k F L K j interp fr (Fin n) z D D' hCoeffs4 hDExt).1 μ m bounds_pull⟩
  have t := mid (w := w) hDualDerivations weighted_section_properties uniform_bound_of_analytic_frame_estimates all large_degree_section_generation hDExt (hBaseChange.1 k F L K j hCoeffs4.fg interp fr).1 p' ⟨w0, j ∘ y, j G, (isTranscendenceBasis_iff_comp fr y).1 ty, (map_ne_zero j).2 hGNeZero, by
      rw [u]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨_, hG 1 (.inl rfl), by rw [mul_one, mul_one]⟩
      · exact Submodule.subset_span ⟨_, hG _ (.inr ⟨i, rfl⟩), map_mul j G (y i)⟩⟩ hm
  rw [u] at t
  exact BoundedRepresentationTransfer.dropUnit j (hBaseChange.1 k F L K j hCoeffs4.fg interp fr).2.1 t

attribute [local irreducible] weightedSections
theorem mem_hom_iff_intertwines (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) {g : K} : g ∈ weightedSections D μ m ↔ AdaptedHeightBound D μ m (fun _ => 1) g := ((weighted_section_properties k K hCoeffs4.fg (Fin n) z D hCoeffs4).1 μ m).1 g

theorem embed2 (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) : UniformPoints2.CertificateWiring.controlledRatioField D μ m = adjoin k {a | ∃ g ∈ weightedSections D μ m, ∃ g' ∈ weightedSections D μ m, a = g / g'} := by
  simp only [UniformPoints2.CertificateWiring.controlledRatioField, filteredWindow, mem_hom_iff_intertwines weighted_section_properties hCoeffs4, exists_and_left]

theorem control_zero_mul (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) {a b : K} (p : AdaptedHeightBound D μ 0 (fun _ => 1) a) (q : AdaptedHeightBound D μ 0 (fun _ => 1) b) : AdaptedHeightBound D μ 0 (fun _ => 1) (a * b) := by
  have := ((control_assignment_properties_proof k K hCoeffs4.fg (Fin n) z D hCoeffs4 μ 0 fun _ => 1).2.2 a p).1 0 (fun _ => 1) b q
  rw [add_zero] at this
  exact fun O o π u => (this O o π u).mono (mul_one 1).le

theorem reduce2 (level2 : UniformBounds2.uniformGeneralTypeBound) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (lw : Lw D μ w) :
    ∃ ν v, (∀ O, 0 < ν O) ∧ GenericMultiplicityOne k ν ∧ Lw D ν v ∧ ∀ m, weightedSections D ν m ≤ weightedSections D μ m := by
  obtain ⟨hlPos8, y, g, ty, hStepAux5, h⟩ := lw
  obtain ⟨v, w0, G, hDegBound51, hG⟩ := perm_apply_eq_of_fixes_torsion control_assignment_properties_proof level2 hCoeffs4 hT hlPos8 ty hStepAux5 fun a q => (mem_hom_iff_intertwines weighted_section_properties hCoeffs4).1 (h a q)
  obtain ⟨ν, hNuDef⟩ : ∃ ν : ValuationSubring K → ℕ, (fun O => if μ O = 0 then v else μ O) = ν := ⟨_, rfl⟩
  have hNuPos : ∀ O, 0 < ν O ∧ (μ O = 0 ∨ ν O = μ O) := fun O => by
    rw [← hNuDef]
    beta_reduce
    split_ifs with c
    exacts [⟨w0, .inl c⟩, ⟨Nat.pos_of_ne_zero c, .inr rfl⟩]
  rw [hNuDef] at hG
  exact ⟨ν, v, fun O => (hNuPos O).1, ⟨T, fun O _ c => ((hNuPos O).2.resolve_left ((hT O c).trans_ne one_ne_zero)).trans (hT O c)⟩, ⟨w0, y, G, ty, hDegBound51, fun a q => (mem_hom_iff_intertwines weighted_section_properties hCoeffs4).2 (hG a q)⟩,
    fun m a q => (mem_hom_iff_intertwines weighted_section_properties hCoeffs4).2 (((control_assignment_properties_proof k K hCoeffs4.fg (Fin n) z D hCoeffs4 ν m fun _ => 1).2.2 a ((mem_hom_iff_intertwines weighted_section_properties hCoeffs4).1 q)).2.1 (fun _ => 1) μ
      fun O => ⟨le_rfl, (hNuPos O).2.imp_right fun c => ⟨(hNuPos O).1, c.le⟩⟩)⟩

theorem low (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) (interp : FinitenessOverClosure k K) (bounds_pull : GenericMultiplicityOne k μ) (al : Algebra.IsAlgebraic (UniformPoints2.CertificateWiring.controlledRatioField D μ w) K) :
    Lw D μ w ∨ ∀ E : IntermediateField k K, E = ⊤ := by
  rw [embed2 weighted_section_properties hCoeffs4] at al
  obtain ⟨-, a, -, c⟩ := (weighted_section_properties k K hCoeffs4.fg (Fin n) z D hCoeffs4).1 μ w
  rcases w.eq_zero_or_pos with rfl | hlPos8
  · exact .inr (triv interp al (.inr ⟨a bounds_pull, fun a p b q => (mem_hom_iff_intertwines weighted_section_properties hCoeffs4).2 (control_zero_mul control_assignment_properties_proof hCoeffs4 ((mem_hom_iff_intertwines weighted_section_properties hCoeffs4).1 p) ((mem_hom_iff_intertwines weighted_section_properties hCoeffs4).1 q))⟩))
  · exact (Classical.em (weightedSections D μ w = ⊥)).elim (fun n0 => .inr (triv interp al (.inl n0))) fun n0 => .inl (c hlPos8 n0 al)

theorem filtered_adjoin_eq_top (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (level2 : UniformBounds2.uniformGeneralTypeBound) (hBaseChange : UniformBounds2.BaseChangeProperties2) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (uniform_bound_of_analytic_frame_estimates : UniformPoints2.C.WeightedSectionTransfer) (all : UniformPoints2.C.DoubleExponentialBasisBound) (large_degree_section_generation : UniformPoints2.C.LargeDegreeSectionGeneration) (hCoeffs4 : TranscendenceBasisWithDualDerivations z D) (interp : FinitenessOverClosure k K)
    {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (al : Algebra.IsAlgebraic (UniformPoints2.CertificateWiring.controlledRatioField D μ w) K) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : UniformPoints2.CertificateWiring.controlledRatioField D μ m = ⊤ := by
  rcases low control_assignment_properties_proof weighted_section_properties hCoeffs4 interp ⟨T, fun O _ => hT O⟩ al with lw | t
  · obtain ⟨ν, v, a, b, c, d⟩ := reduce2 level2 control_assignment_properties_proof weighted_section_properties hCoeffs4 hT lw
    have g := ratios_generate_mono (SetLike.coe_subset_coe.2 (d m)) (top hDualDerivations hBaseChange weighted_section_properties uniform_bound_of_analytic_frame_estimates all large_degree_section_generation hCoeffs4 interp a b c hm)
    rw [embed2 weighted_section_properties hCoeffs4]
    simpa only [RatiosGenerate, SetLike.mem_coe] using g
  · exact t _

omit [CharZero k] in
theorem transcendenceBasisWithDualDerivations_of_matrix_eq_one (fg : (⊤ : IntermediateField k K).FG) (hTransBasis17 : IsTranscendenceBasis k z) (du : (Matrix.of fun i j => D i (z j)) = 1) : TranscendenceBasisWithDualDerivations z D :=
  ⟨fg, hTransBasis17, fun a b => by rw [← Matrix.one_apply, ← du, Matrix.of_apply]⟩

theorem htPos2 (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (level2 : UniformBounds2.uniformGeneralTypeBound) (hBaseChange : UniformBounds2.BaseChangeProperties2) (control_assignment_properties_proof : UniformBounds2.ControlAssignmentProperties) (weighted_section_properties : UniformPoints2.C.WeightedSectionProperties) (uniform_bound_of_analytic_frame_estimates : UniformPoints2.C.WeightedSectionTransfer) (all : UniformPoints2.C.DoubleExponentialBasisBound) (large_degree_section_generation : UniformPoints2.C.LargeDegreeSectionGeneration) : UniformPoints2.C.ControlledRatiosAtDoubleExponentialLevel := by
  intro n k K _ _ _ _ z D fg interp hTransBasis17 du μ T hT hl m hm
  obtain ⟨l, al⟩ := hl
  refine filtered_adjoin_eq_top hDualDerivations level2 hBaseChange control_assignment_properties_proof weighted_section_properties uniform_bound_of_analytic_frame_estimates all large_degree_section_generation (transcendenceBasisWithDualDerivations_of_matrix_eq_one fg hTransBasis17 du) interp hT al (le_of_eq_of_le ?_ (ge_iff_le.1 hm))
  with_reducible_and_instances rfl

end UniformPoints2.DerivationFiltration.C
