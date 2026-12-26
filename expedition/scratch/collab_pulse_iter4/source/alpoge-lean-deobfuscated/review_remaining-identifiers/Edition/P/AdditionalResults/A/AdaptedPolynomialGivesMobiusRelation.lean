/- Reading edition
Shows admissible specialization is preserved under variable swap and proves that an
adapted auxiliary polynomial yields a bilinear relation between the two embeddings on most
points.
-/

import P.AdditionalResults.T.TorsionProofIngredientAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace TwoEmbeddingInterpolation.Resultant3
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem admissible_spec_swap {L : Type} [Field L] (G : L[X][X]) (n : ℕ) : ∀ v, SplitsToDepth G n v → SplitsToDepth (swap G) n v := by
  induction n with
  | zero => exact fun v _ => admissibleSpec_zero _ v
  | succ n ih =>
    intro v h
    rw [admissibleSpec_succ_iff] at h ⊢
    rw [Bivariate.swap_swap_apply]
    exact ⟨h.2.1, h.1, fun r hr => ih r (h.2.2.2 r hr), fun r hr => ih r (h.2.2.1 r hr)⟩

private theorem ev_eq_zero_of_dvd {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) {z : L × L} (hz : ev G z = 0) : ev H z = 0 := by
  obtain ⟨R, rfl⟩ := h
  unfold ev at hz ⊢
  rw [evalEval_mul, hz, zero_mul]

theorem hScaleEstimate2 : exists_swapped_interval_data → BoxPolynomialBasics → SupportingConditions → LargeComponentHasGenericHeightRatio → NoOrderedComponentPair → MobiusRelationOfAdapted := by
  intro grid bound hLowerBound e1 noPolarFixedPair K L _ _ _ _ S thetaChar hTLeH
  have one : ∀ (S : PairedEmbeddingData K L) (thetaChar SampleDomain : L[X][X]), S.IsSplittingRelation thetaChar → S.IsLargeComponent thetaChar SampleDomain → degreeInX SampleDomain = 1 := by
    intro S thetaChar SampleDomain hp hh
    obtain ⟨ρ, hρ⟩ := e1 K L S thetaChar SampleDomain hp.1 hh
    by_contra h
    exact noPolarFixedPair K L S thetaChar SampleDomain SampleDomain ρ ρ ⟨hp, hh, hh, hρ, hρ, le_rfl, (mul_comm _ _).le, fun h' => h h'.1⟩
  have hBoundAt := fun G : L[X][X] => bound L S.P.m S.P.m 0 0 G 0
  have hSwapEval : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (hBoundAt G).2.2.2.2.2.2.1 (x, y)
  obtain ⟨Λ', hΛ⟩ := grid K L S.s S.s' S.P.p₀ S.Λ
  let S' : PairedEmbeddingData K L := ⟨S.P, S.U, S.s', S.s, Λ', S.A', S.A, S.X, S.t, S.hD, S.hU, hΛ ▸ S.hwt, S.hX, S.fits', S.fits2⟩
  have hSwapSpec : S'.IsSplittingRelation (swap thetaChar) :=
    ⟨⟨by simpa using hTLeH.1.1, (hBoundAt thetaChar).2.2.2.1.1 hTLeH.1.2.1, fun x hx =>
      ⟨(hSwapEval thetaChar _ _).trans (hTLeH.1.2.2 x hx).1, (hSwapEval thetaChar _ _).trans (hTLeH.1.2.2 x hx).2⟩⟩,
      fun x hx => ⟨admissible_spec_swap _ _ _ (hTLeH.2 x hx).2, admissible_spec_swap _ _ _ (hTLeH.2 x hx).1⟩⟩
  have one' : ∀ SampleDomain, S.IsLargeComponent thetaChar SampleDomain → yDegree SampleDomain = 1 := by
    intro SampleDomain hh
    rw [← (hBoundAt SampleDomain).2.2.2.2.2.2.2.1]
    refine one S' (swap thetaChar) (swap SampleDomain) hSwapSpec ⟨(hBoundAt SampleDomain).2.2.2.2.2.2.2.2.2.1 _ hh.1, _root_.map_dvd swap hh.2.1, ?_⟩
    refine hh.2.2.trans_le (card_le_card fun x hx => ?_)
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, (hSwapEval SampleDomain _ _).trans (mem_filter.1 hx).2⟩
  have assoc : ∀ O₁ O₂, S.IsLargeComponent thetaChar O₁ → S.IsLargeComponent thetaChar O₂ → Associated O₁ O₂ := by
    intro O₁ O₂ h₁ h₂
    obtain ⟨ρ₁, r₁⟩ := e1 K L S thetaChar O₁ hTLeH.1 h₁
    obtain ⟨ρ₂, r₂⟩ := e1 K L S thetaChar O₂ hTLeH.1 h₂
    have a₁ := one S thetaChar O₁ hTLeH h₁
    have a₂ := one S thetaChar O₂ hTLeH h₂
    have b₁ := one' O₁ h₁
    have b₂ := one' O₂ h₂
    by_contra h
    rcases le_total ρ₁ ρ₂ with r | r
    · exact noPolarFixedPair K L S thetaChar O₁ O₂ ρ₁ ρ₂ ⟨hTLeH, h₁, h₂, r₁, r₂, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2⟩
    · exact noPolarFixedPair K L S thetaChar O₂ O₁ ρ₂ ρ₁ ⟨hTLeH, h₂, h₁, r₂, r₁, r, by rw [a₁, a₂, b₁, b₂], fun h' => h h'.2.symm⟩
  obtain ⟨F, hF, cover, hfac⟩ := (hLowerBound L S.P.m thetaChar hTLeH.1.1 hTLeH.1.2.1).1
  have hm := S.P.m_ge_three
  have hN : S.P.m ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
    omega
  have trimProfile : ((F.filter fun SampleDomain => ¬ S.IsLargeComponent thetaChar SampleDomain).biUnion S.on).card ≤ 2 * S.P.m * S.P.N := by
    refine (card_biUnion_le_card_mul _ _ S.P.N fun SampleDomain hO => ?_).trans
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hF))
    obtain ⟨hO, hn⟩ := mem_filter.1 hO
    by_contra hc
    push Not at hc
    have inj : Function.Injective S.pairedImage := fun a b h => S.s.injective (congrArg Prod.fst h)
    refine hn ⟨(hfac SampleDomain hO).2 ((S.on SampleDomain).image S.pairedImage) ?_ ?_ ?_ ?_, (hfac SampleDomain hO).1, hc⟩
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact (mem_filter.1 hx).2
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s.injective h]
    · intro z hz z' hz' h
      obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 hz)
      obtain ⟨x', -, rfl⟩ := mem_image.1 (mem_coe.1 hz')
      rw [S.s'.injective h]
    · rw [card_image_of_injective _ inj]; omega
  have hCardBound : ∀ X' : Finset K, (∀ SampleDomain, S.IsLargeComponent thetaChar SampleDomain → S.on SampleDomain ⊆ X') → S.X.card ≤ X'.card + 2 * S.P.m * S.P.N := by
    intro X' h
    refine le_trans (card_le_card fun x hx => ?_) ((card_union_le X' _).trans (Nat.add_le_add_left trimProfile _))
    obtain ⟨SampleDomain, hO, hz⟩ := cover _ (hTLeH.1.2.2 x hx).1
    have hon : x ∈ S.on SampleDomain := mem_filter.2 ⟨hx, hz⟩
    by_cases hh : S.IsLargeComponent thetaChar SampleDomain
    · exact mem_union_left _ (h SampleDomain hh hon)
    · exact mem_union_right _ (mem_biUnion.2 ⟨SampleDomain, mem_filter.2 ⟨hO, hh⟩, hon⟩)
  by_cases hex : ∃ SampleDomain, S.IsLargeComponent thetaChar SampleDomain
  · obtain ⟨SampleDomain, hO⟩ := hex
    obtain ⟨hOneBound, dX⟩ := (bound L 1 1 0 0 SampleDomain 0).2.2.2.2.2.1.1 ⟨(one S thetaChar SampleDomain hTLeH hO).le, (one' SampleDomain hO).le⟩
    have e : SampleDomain = C (C ((SampleDomain.coeff 1).coeff 1) * X + C ((SampleDomain.coeff 1).coeff 0)) * X +
        C (C ((SampleDomain.coeff 0).coeff 1) * X + C ((SampleDomain.coeff 0).coeff 0)) := by
      rw [← eq_X_add_C_of_natDegree_le_one (dX 1), ← eq_X_add_C_of_natDegree_le_one (dX 0)]
      exact eq_X_add_C_of_natDegree_le_one hOneBound
    refine ⟨(SampleDomain.coeff 1).coeff 1, (SampleDomain.coeff 0).coeff 1, (SampleDomain.coeff 1).coeff 0, (SampleDomain.coeff 0).coeff 0, ?_, S.on SampleDomain,
      filter_subset _ _, hCardBound _ fun O h x hx => mem_filter.2 ⟨(mem_filter.1 hx).1,
        ev_eq_zero_of_dvd (assoc O SampleDomain h hO).dvd (mem_filter.1 hx).2⟩, fun x hx => ?_⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      rw [h₁, h₂, h₃, h₄] at e
      exact hO.1.1.ne_zero (by simpa using e)
    · have h := (mem_filter.1 hx).2
      rw [e] at h
      simp only [ev, PairedEmbeddingData.pairedImage, evalEval_add, evalEval_mul, evalEval_C, evalEval_X, eval_add, eval_mul, eval_C,
        eval_X] at h
      linear_combination h
  · exact ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, hCardBound _ fun O h => absurd ⟨O, h⟩ hex,
      fun x hx => absurd hx (notMem_empty x)⟩

end TwoEmbeddingInterpolation.Resultant3
