/- Reading edition
Extends the height estimate for four nonzero terms to allow a zero coordinate. In the
three-term case it splits a suitable term a into 2a and −a, preserving the sum and
preventing pairwise cancellation.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace off_lines_bound_of_four_nonzero_terms

theorem height_special_vector (F : Type) [Field F] [NumberField F] :
    logHeight ![(1 : F), -2, 2, 2] ≤ finrank ℚ F * Real.log 2 := by
  have h1 : ![(1 : F), -2, 2, 2] = (![-1, 1] ∘ ![1, 0, 1, 1]) * (![2, 1] ∘ ![1, 0, 0, 0]) := by
    ext j; fin_cases j <;> simp
  have h2 : logHeight ![(-1 : F), 1] = 0 := by
    rw [← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one]
  have h3 : logHeight ![(2 : F), 1] ≤ finrank ℚ F * Real.log 2 := by
    rw [← logHeight₁_eq_logHeight]
    have := logHeight₁_sum_le (K := F) (Finset.univ : Finset (Fin 2)) (fun _ => 1)
    simp [totalWeight_eq_finrank] at this
    exact this
  rw [h1]
  refine (logHeight_mul_le _ _).trans ?_
  have := logHeight_comp_le ![(1 : Fin 2), 0, 1, 1] ![(-1 : F), 1]
  have := logHeight_comp_le ![(1 : Fin 2), 0, 0, 0] ![(2 : F), 1]
  linarith

theorem ackermann_absorb (d : ℕ) : d + ack 13 28 * d + ack 13 (d + 28) ≤ ack 13 (d + 29) := by
  have e : ack 13 (d + 29) = ack 12 (ack 13 (d + 28)) := ack_succ_succ 12 (d + 28)
  set A := ack 13 (d + 28)
  have h1 : (ack 9 A + 1) ^ 2 ≤ ack 12 A := ack_add_one_sq_lt_ack_add_three 9 A
  have h2 : A < ack 9 A := lt_ack_right 9 A
  have h3 : ack 13 28 ≤ A := ack_mono_right 13 (by omega)
  have h4 : d + 28 < A := lt_ack_right 13 (d + 28)
  rw [e]
  nlinarith


theorem primeLogNormSum_le_add {F : Type} [Field F] [NumberField F] {P Q R : HeightOneSpectrum (𝓞 F) → Prop}
    (hQ : {v | Q v}.Finite) (hR : {v | R v}.Finite) (h : ∀ v, P v → Q v ∨ R v) :
    primeLogNormSum P ≤ primeLogNormSum Q + primeLogNormSum R := by
  classical
  have hP : {v | P v}.Finite := (hQ.union hR).subset fun v hWitness => h v hWitness
  have e : ∀ (S : HeightOneSpectrum (𝓞 F) → Prop) (hS : {v | S v}.Finite),
      primeLogNormSum S = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal) := fun S hS =>
    finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal)) hS
  rw [e P hP, e Q hQ, e R hR]
  have hnn : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    fun v => Real.log_natCast_nonneg _
  calc ∑ v ∈ hP.toFinset, Real.log (Ideal.absNorm v.asIdeal)
      ≤ ∑ v ∈ hQ.toFinset ∪ hR.toFinset, Real.log (Ideal.absNorm v.asIdeal) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => hnn v
        intro v hWitness
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union] at hWitness ⊢
        exact h v hWitness
    _ ≤ _ := by
        rw [← Finset.sum_union_inter]
        have := Finset.sum_nonneg fun v (_ : v ∈ hQ.toFinset ∩ hR.toFinset) => hnn v
        linarith

theorem finite_bad_places {F : Type} [Field F] [NumberField F] {k : F} (hk : k ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F k ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) k).union
    (HeightOneSpectrum.Support.finite (𝓞 F) k⁻¹)).subset fun v hWitness => ?_
  simp only [Set.mem_ofPred_eq, HeightOneSpectrum.Support, Set.mem_union] at hWitness ⊢
  rcases lt_or_gt_of_ne hWitness with h | h
  · right
    rw [map_inv₀]
    exact one_lt_inv_iff₀.mpr ⟨(Valuation.pos_iff _).mpr hk, h⟩
  · left; exact h

theorem primeLogNormSum_two_nonunit_le {F : Type} [Field F] [NumberField F] :
    primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1) ≤ finrank ℚ F * Real.log 2 := by
  classical
  have hT := finite_bad_places (F := F) (k := 2) two_ne_zero
  rw [show primeLogNormSum (fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1) = _ from
    finsum_mem_eq_finite_toFinset_sum (fun v : HeightOneSpectrum (𝓞 F) =>
      Real.log (Ideal.absNorm v.asIdeal)) hT]
  set T := hT.toFinset
  have hpos : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := by
    intro v
    exact_mod_cast (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero v.ne_bot))
  rw [← Real.log_prod (fun v _ => hpos v)]
  have hdvd : ∏ v ∈ T, v.asIdeal ∣ Ideal.span {(2 : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro v _ w _ hvw
      exact Ideal.isCoprime_iff_sup_eq.mpr (v.isMaximal.coprime_of_ne w.isMaximal
        fun h => hvw (HeightOneSpectrum.ext h))
    · intro v hWitness
      simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hWitness
      apply (HeightOneSpectrum.valuation_lt_one_iff_dvd (K := F) v (2 : 𝓞 F)).mp
      have h2 : v.valuation F ((2 : 𝓞 F) : F) = v.valuation F 2 := by
        congr 1
      have h1 := HeightOneSpectrum.valuation_le_one (K := F) v (2 : 𝓞 F)
      rw [h2] at h1 ⊢
      exact lt_of_le_of_ne h1 hWitness
  have hd := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Ideal.absNorm_span_singleton, show (2 : 𝓞 F) = algebraMap ℤ (𝓞 F) 2 by simp,
    Algebra.norm_algebraMap, RingOfIntegers.rank] at hd
  have hn := Nat.le_of_dvd (by simp) hd
  have hn' : ((∏ v ∈ T, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ (2 : ℝ) ^ finrank ℚ F := by
    exact_mod_cast (by simpa using hn)
  rw [← Real.log_pow]
  push_cast at hn'
  exact Real.log_le_log
    (Finset.prod_pos fun v _ => lt_of_le_of_ne (by positivity) (hpos v).symm) hn'


theorem height_le_comp_surj {F : Type} [Field F] [NumberField F] (x : Fin 4 → F) (f : Fin 4 → Fin 4)
    (h : ∀ j, x j ≠ 0 → ∃ k, f k = j) : logHeight x ≤ logHeight (x ∘ f) := by
  rw [logHeight_eq_logHeight_restrict_support]
  have e : (fun i : x.support => x i.val) =
      (x ∘ f) ∘ fun i : x.support => (h i.val (Function.mem_support.mp i.prop)).choose := by
    funext i
    simp [(h i.val (Function.mem_support.mp i.prop)).choose_spec]
  rw [e]
  exact logHeight_comp_le _ _

theorem three_term_property {F : Type} [Field F] [CharZero F] (ta tb tc : F) (hTaNeZero : ta ≠ 0) (hTbNeZero2 : tb ≠ 0)
    (hte : tc ≠ 0) (hs : ta + tb + tc = 0) (hab : ta ≠ tb) (hae : ta ≠ tc) :
    NondegenerateZeroSum ![2 * ta, -ta, tb, tc] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four]; linear_combination hs
  · intro j; fin_cases j <;> simp [hTaNeZero, hTbNeZero2, hte]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first
    | (exact fun h => hTaNeZero (by linear_combination h))
    | (exact fun h => hae (by linear_combination h - hs))
    | (exact fun h => hab (by linear_combination h - hs))
    | (exact fun h => hab (by linear_combination -h))
    | (exact fun h => hae (by linear_combination -h))
    | (exact fun h => hTaNeZero (by linear_combination hs - h))

theorem height_inv_scaled_le {F : Type} [Field F] [NumberField F] (c : Fin 4 → F)
    (a b e : Fin 4) :
    logHeight (![2 * c a, -c a, c b, c e])⁻¹ ≤ logHeight c⁻¹ + finrank ℚ F * Real.log 2 := by
  have h : (2 : F) • (![2 * c a, -c a, c b, c e])⁻¹ =
      ![(1 : F), -2, 2, 2] * (c⁻¹ ∘ ![a, a, b, e]) := by
    ext j; fin_cases j <;> simp; field_simp
  rw [← logHeight_smul_eq_logHeight _ (two_ne_zero : (2 : F) ≠ 0), h]
  have := logHeight_mul_le ![(1 : F), -2, 2, 2] (c⁻¹ ∘ ![a, a, b, e])
  have := logHeight_comp_le ![a, a, b, e] c⁻¹
  have := height_special_vector F
  linarith

theorem sourceHeightLe_of_three_nonzero_terms (hD : FourNonzeroTermsHeightBound) {F : Type} [Field F] [NumberField F] {N : ℕ} (hN : 7 ≤ N)
    (hNNeEight : N ≠ 8) {c x : Fin 4 → F} (hc : ∀ i, c i ≠ 0) (a b e : Fin 4)
    (hcov : ∀ j, x j ≠ 0 → j = a ∨ j = b ∨ j = e) (ha : c a * x a ^ N ≠ 0)
    (hb : c b * x b ^ N ≠ 0) (he : c e * x e ^ N ≠ 0)
    (hs : c a * x a ^ N + c b * x b ^ N + c e * x e ^ N = 0)
    (hab : c a * x a ^ N ≠ c b * x b ^ N) (hae : c a * x a ^ N ≠ c e * x e ^ N) :
    sourceHeightLe 29 N c x := by
  set f : Fin 4 → Fin 4 := ![a, a, b, e] with hf
  set c' : Fin 4 → F := ![2 * c a, -c a, c b, c e] with hc'
  have hP : NondegenerateZeroSum fun j => c' j * (x ∘ f) j ^ N := by
    have : (fun j => c' j * (x ∘ f) j ^ N) =
        ![2 * (c a * x a ^ N), -(c a * x a ^ N), c b * x b ^ N, c e * x e ^ N] := by
      ext j; fin_cases j <;> (simp [c', f]; try ring)
    rw [this]
    exact three_term_property _ _ _ ha hb he hs hab hae
  have hH := hD F N hN hNNeEight c' (x ∘ f) hP
  unfold sourceHeightLe at hH ⊢
  have h1 : logHeight x ≤ logHeight (x ∘ f) := by
    refine height_le_comp_surj x f fun j hj => ?_
    rcases hcov j hj with h | h | h
    · exact ⟨0, by simp [f, h]⟩
    · exact ⟨2, by simp [f, h]⟩
    · exact ⟨3, by simp [f, h]⟩
  have h2 := height_inv_scaled_le c a b e
  have hfin : {v : HeightOneSpectrum (𝓞 F) | ∃ i, v.valuation F (c i) ≠ 1}.Finite := by
    rw [Set.ofPred_exists]
    exact Set.finite_iUnion fun i => finite_bad_places (hc i)
  have h3 : (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c' i) ≠ 1) ≤
      (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => ∃ i, v.valuation F (c i) ≠ 1) +
        primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => v.valuation F 2 ≠ 1 := by
    refine primeLogNormSum_le_add hfin (finite_bad_places two_ne_zero) fun v hWitness => ?_
    obtain ⟨i, hi⟩ := hWitness
    by_contra hcon
    push Not at hcon
    apply hi
    fin_cases i <;> simp [c', hcon.1, hcon.2]
  have h4 := primeLogNormSum_two_nonunit_le (F := F)
  have h5 : ((finrank ℚ F : ℕ) : ℝ) + (ack 13 28 : ℕ) * (finrank ℚ F : ℕ) +
      (ack 13 (finrank ℚ F + 28) : ℕ) ≤ (ack 13 (finrank ℚ F + 29) : ℕ) := by
    exact_mod_cast ackermann_absorb (finrank ℚ F)
  have hdisc : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ (ack 13 28 : ℕ) := Nat.cast_nonneg _
  have hNNonneg15 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hx : (N : ℝ) * logHeight x ≤ N * logHeight (x ∘ f) := mul_le_mul_of_nonneg_left h1 hNNonneg15
  have hdl : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F := by nlinarith
  have hAckBound : ((ack 13 28 : ℕ) : ℝ) * (primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) => ∃ i,
      v.valuation F (c' i) ≠ 1) ≤ (ack 13 28 : ℕ) * ((primeLogNormSum fun v : HeightOneSpectrum (𝓞 F) =>
        ∃ i, v.valuation F (c i) ≠ 1) + finrank ℚ F) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have hAckDiff : ((ack 13 (finrank ℚ F + 29) : ℕ) - (ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) * 1 ≤
      ((ack 13 (finrank ℚ F + 29) : ℕ) - (ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) *
        (1 + Real.log |(discr F : ℝ)|) := by
    refine mul_le_mul_of_nonneg_left hdisc ?_
    nlinarith
  nlinarith

theorem source_height_le_of_three_term_relation (hD : FourNonzeroTermsHeightBound) {F : Type} [Field F] [NumberField F] {N : ℕ} (hN : 7 ≤ N)
    (hNNeEight : N ≠ 8) {c x : Fin 4 → F} (hc : ∀ i, c i ≠ 0) (p q r : Fin 4)
    (hcov : ∀ j, x j ≠ 0 → j = p ∨ j = q ∨ j = r) (hp : c p * x p ^ N ≠ 0)
    (hq : c q * x q ^ N ≠ 0) (hr : c r * x r ^ N ≠ 0)
    (hs : c p * x p ^ N + c q * x q ^ N + c r * x r ^ N = 0) : sourceHeightLe 29 N c x := by
  by_cases hpq : c p * x p ^ N = c q * x q ^ N
  · refine sourceHeightLe_of_three_nonzero_terms hD hN hNNeEight hc r p q (fun j hj => ?_) hr hp hq (by linear_combination hs) ?_ ?_
    · rcases hcov j hj with h | h | h <;> simp [h]
    · intro h; apply hp; linear_combination (hs + hpq - h) / 3
    · intro h; apply hp; linear_combination (hs + 2 * hpq - h) / 3
  by_cases hpr : c p * x p ^ N = c r * x r ^ N
  · refine sourceHeightLe_of_three_nonzero_terms hD hN hNNeEight hc q p r (fun j hj => ?_) hq hp hr (by linear_combination hs) ?_ ?_
    · rcases hcov j hj with h | h | h <;> simp [h]
    · intro h; apply hp; linear_combination (hs + hpr - h) / 3
    · intro h; apply hp; linear_combination (hs + 2 * hpr - h) / 3
  exact sourceHeightLe_of_three_nonzero_terms hD hN hNNeEight hc p q r hcov hp hq hr hs hpq hpr

end off_lines_bound_of_four_nonzero_terms

theorem off_lines_bound_of_four_nonzero_terms : OffLinesFromFourNonzeroTerms := by
  intro hD F _ _ N hN hNNeEight c x hc hsum hNBound2
  have hNNeZero : N ≠ 0 := by omega
  by_cases h0 : ∀ i, x i ≠ 0
  · have hH := hD F N hN hNNeEight c x
      ⟨hsum, fun i => mul_ne_zero (hc i) (pow_ne_zero _ (h0 i)), hNBound2⟩
    unfold sourceHeightLe at hH ⊢
    have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
      have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      linarith [Real.log_nonneg this]
    have hA : ((ack 13 (finrank ℚ F + 28) : ℕ) : ℝ) ≤ (ack 13 (finrank ℚ F + 29) : ℕ) := by
      exact_mod_cast ack_mono_right 13 (by omega)
    nlinarith
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  have ht : ∀ j, j ≠ i → c j * x j ^ N ≠ 0 := by
    intro j hj h
    apply hNBound2 j i hj
    rw [h, hi, zero_pow hNNeZero, mul_zero, add_zero]
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hi
  · refine off_lines_bound_of_four_nonzero_terms.source_height_le_of_three_term_relation hD hN hNNeEight hc 1 2 3 (fun j hj => ?_) (ht 1 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow hNNeZero] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine off_lines_bound_of_four_nonzero_terms.source_height_le_of_three_term_relation hD hN hNNeEight hc 0 2 3 (fun j hj => ?_) (ht 0 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow hNNeZero] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine off_lines_bound_of_four_nonzero_terms.source_height_le_of_three_term_relation hD hN hNNeEight hc 0 1 3 (fun j hj => ?_) (ht 0 (by decide))
      (ht 1 (by decide)) (ht 3 (by decide))
      (by rw [hi, zero_pow hNNeZero] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all
  · refine off_lines_bound_of_four_nonzero_terms.source_height_le_of_three_term_relation hD hN hNNeEight hc 0 1 2 (fun j hj => ?_) (ht 0 (by decide))
      (ht 1 (by decide)) (ht 2 (by decide))
      (by rw [hi, zero_pow hNNeZero] at hsum; linear_combination hsum)
    fin_cases j <;> simp_all

end ArithmeticCore.PlaneOctic2
