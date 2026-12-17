/- Reading edition
Combines the improvement step with many arithmetic, model, and saturation inputs to derive
an improved local estimate, then iterates it to obtain a uniform bound.
-/

import P.SurfaceInequalities.S.SubfieldLiftAndTangentFrameComparison

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem improvement_step : SlopeLowerBoundStep := by
  intro k l hF hM hP hG hL hE hIndexJ hU hS hInput64 L Ω K _ _ _ _ _ t x ht hx B hB C₀ ι _ s₀ hs₀ a ha D hD
  have hC := k.saturated_of_lift_base
  obtain ⟨n, m, φ₀, hn, hm, hφ₀, hV⟩ := hU L Ω K t x ht hx D hD
  obtain ⟨-, hBasis30, hRest25⟩ := hIndexJ Ω K x hx
  obtain ⟨C, j, -, hT, hj, -⟩ := hRest25 C₀ C₀ (insert φ₀ (D.support.biUnion fun T => T.1))
  obtain ⟨φ, rfl⟩ := hT φ₀ (Finset.mem_insert_self _ _)
  have hφ := (map_ne_zero _).1 hφ₀
  choose s' a1 _ a3 hMulLeftLe using fun T : D.support => C.lift T.1 fun a h =>
    hT a (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨T.1, T.2, h⟩))
  obtain ⟨d, -, -, d2⟩ := hE L Ω _ t ht _ j C₀.y (hBasis30 C₀).1
  have ha' : ∀ Q, a ≤ negativeFirstMoment L (j ∘ s₀) t Q := fun Q => by
    obtain ⟨P, hP⟩ := (d2 ι s₀ hs₀).1 Q
    exact hP ▸ ha P
  have hs : j ∘ s₀ ≠ 0 := comp_ring_hom_ne_zero (j : C₀.F →+* C.F) hs₀
  rw [show algebraMap C₀.F K ∘ s₀ = algebraMap C.F K ∘ (j ∘ s₀) from funext fun i => (hj _).symm]
  generalize j ∘ s₀ = s at hs ha'
  obtain ⟨Φ₀, c₀⟩ := exists_finset_containing_section_ratios hs
  choose Φ' c' using fun T => exists_finset_containing_section_ratios (a3 T)
  have c1 := c₀.mono (Finset.subset_union_left (s₂ := Finset.univ.biUnion Φ'))
  have c2 := fun T => (c' T).mono ((Finset.subset_biUnion_of_mem Φ' (Finset.mem_univ T)).trans
    (Finset.subset_union_right (s₁ := Φ₀)))
  obtain ⟨σ, hσ, hz⟩ := exists_growth_section_avoiding hP hG ht c1 (principalDivisor Ω φ + ∑ T : D.support, m T • poleDivisor Ω (s' T)).support
  obtain ⟨e1, e2⟩ := hM L Ω _ t ht ι s hs D.support _ s' (fun T => m T) φ σ _ _ (fun _ => 1) c1 c2 hσ hφ rfl
    (fun y => or_iff_not_imp_left.2 fun h => hz y (Finsupp.mem_support_iff.2 h))
    (fun b => ⟨one_ne_zero, fun V h e he => by
      obtain ⟨V', hV'⟩ := hL _ K (algebraMap C.F K) V
      have := hV V' ((l.under L Ω t ht K V').1.2 ⟨b, fun c hc => by
        rw [IsScalarTower.algebraMap_apply Ω C.F K, hV']
        exact h c hc⟩) (fun T => (e T).1) fun T => ⟨(e T).2, a1 T _ ▸ (map_ne_zero _).2 (he T).1, fun u hu => by
          have := (hV' _).2 ((he T).2 ⟨u, hu⟩)
          rwa [map_div₀, a1, a1] at this⟩
      rw [← hV']
      simpa [a1] using this⟩) (by simpa [neg_log_one] using (HasMeanValue.map_zero10 (k.hMoment3 ht)).1)
  simp only [map_one, neg_log_one, (HasMeanValue.map_zero10 (k.hMoment3 ht)).2, zero_mul, add_zero] at e2
  have hIndexSum : ((principalDivisor Ω φ + ∑ T : D.support, m T • poleDivisor Ω (s' T)).indexWeight : ℝ) = ∑ T : D.support, m T * (poleDivisor Ω (s' T)).indexWeight := by
    rw [Divisor2.degree_add3, hC.gluingBound Ω _ φ hφ, zero_add]
    induction (Finset.univ : Finset D.support) using Finset.induction_on with
    | empty => simp [Divisor2.indexWeight]
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Divisor2.degree_add3, Divisor2.degree_zsmul, Int.cast_add, ih,
        Int.cast_add]
  generalize principalDivisor Ω φ + ∑ T : D.support, m T • poleDivisor Ω (s' T) = E at e1 e2 hIndexSum
  have hIndexBound : a * E.indexWeight ≤ E.sum fun y i => i * negativeFirstMoment L s t y := by
    rw [Divisor2.indexWeight, Finsupp.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (ha' y) (Int.cast_nonneg (e1 y)))
  have lin : ∀ N, n * B N D = ∑ T : D.support, m T * B N (Finsupp.single T.1 1) := fun N => by
    rw [Finset.sum_coe_sort D.support fun T => m T * B N (Finsupp.single T 1)]
    conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_one (D T), ← smul_eq_mul (D T), ← Finsupp.smul_single, map_smul, Rat.smul_def, ← mul_assoc]
    congr 1
    exact_mod_cast (hm T).symm
  have r1 : finrank Ω⟮C.y⟯ C.F * (n * B (eval2 K t) D) = E.indexWeight := by
    rw [lin, hIndexSum, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← hMulLeftLe, hInput64 L Ω K t x ht hx B hB C _ _ (a3 T), Int.cast_mul]
  have r2 : finrank Ω⟮C.y⟯ C.F * (n * B (localSelection (algebraMap C.F K ∘ s)) D) = ∑ T : D.support, m T * intersectionValue L t (s' T) s σ := by
    rw [lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← hMulLeftLe, hS L Ω K t x ht hx B hB, hB.intersectionValue C c1 (c2 T) hσ]
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (hBasis30 C).2)) (Nat.cast_pos.2 hn)
  rw [r2, mul_left_comm (n : ℝ), mul_left_comm, r1]
  exact hIndexBound.trans e2

theorem uniform_bound_from_improvement : IntersectionPairingOfInputs := by
  intro k hF hN hP hG hV hIndexJ hS hInput64 hK L Ω K _ _ _ _ _ t x ht hx B hB
  obtain ⟨⟨C₁⟩, hBasis30, hRest25⟩ := hIndexJ Ω K x hx
  refine ⟨hS L Ω K t x ht hx B hB, fun T D hD => ?_, fun F _ _ _ _ _ y hy ι _ s hs => ?_⟩
  · obtain ⟨C, -, -, hT, -⟩ := hRest25 C₁ C₁ T.1
    obtain ⟨s, -, -, a2, a3⟩ := C.lift T hT
    simpa [a3] using hK L Ω K t x ht hx B hB C _ s a2 0 (fun P => ((hF L Ω _ t ht _ s a2).1 P).2.2.2.2.2) D hD
  refine ⟨hInput64 L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs, fun κ _ s' hs' => ?_, hK L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs,
    fun hd => ?_⟩
  · obtain ⟨Φ, c1, c2⟩ := exists_common_padded_refinement hs hs'
    obtain ⟨Z, hZSpec, hZBound⟩ := hG L Ω F t ht ι s hs Φ ∅ c1
    refine ⟨Z, hZSpec, fun l hl σ e => ?_⟩
    have hσ : Good L t Φ s σ := e ▸ (hZBound l hl).1
    exact ⟨hσ.1, (mean_section_gauge_eq_coeff_degree k hN ht hs hσ.1 hσ.2.1).1, hB.intersectionValue ⟨F, y, hy⟩ c1 c2 hσ⟩
  · obtain ⟨Φ, c1⟩ := exists_finset_containing_section_ratios hs
    obtain ⟨σ, hσ, -⟩ := exists_growth_section_avoiding hP hG ht c1 ∅
    obtain ⟨c, hc⟩ := hV L Ω F t ht ι s hs Φ σ c1 hσ hd
    exact ⟨c, fun n => ⟨hN L Ω F t ht ι s hs n, (hc n).trans_eq (by rw [← hB.intersectionValue ⟨F, y, hy⟩ c1 c1 hσ])⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
