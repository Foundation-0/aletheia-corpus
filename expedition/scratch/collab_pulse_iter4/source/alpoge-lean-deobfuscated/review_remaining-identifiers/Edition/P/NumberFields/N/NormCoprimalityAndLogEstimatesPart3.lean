/- Reading edition
Proves that coprimality to a prime prevents dividing the norm, two sided log norm bounds
for shifted integers, truncation norm bounds, a weighted sum estimate, and assembles
arithmetic reduction estimates.
-/

import P.NumberFields.A.ArithmeticJetReductionStatementsPart3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination

namespace ArithmeticReductionEstimates

theorem prime_not_dvd_norm_of_coprime {F : Type} [Field F] [NumberField F] {u : 𝓞 F} {p : ℕ} (hp : p.Prime)
    (hu : u ≠ 0) (h : IsCoprime u (p : 𝓞 F)) : ¬ (p : ℤ) ∣ Algebra.norm ℤ u := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hN : Nat.card (𝓞 F ⧸ Ideal.span {u}) = (Algebra.norm ℤ u).natAbs := by
    rw [← Ideal.absNorm_span_singleton, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hNormNatAbsNeZero : (Algebra.norm ℤ u).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hu)
  have : Finite (𝓞 F ⧸ Ideal.span {u}) := Nat.finite_of_card_ne_zero (hN ▸ hNormNatAbsNeZero)
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 F ⧸ Ideal.span {u}) p
    (hN ▸ Int.natCast_dvd.1 hdvd)
  obtain ⟨a, b, hab⟩ := h
  have hu0 : Ideal.Quotient.mk (Ideal.span {u}) u = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self u)
  have hunit : Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {u})) hab
    simpa [hu0] using this
  have hpx : (p : 𝓞 F ⧸ Ideal.span {u}) * x = 0 := by
    rw [← nsmul_eq_mul]; exact hx ▸ addOrderOf_nsmul_eq_zero x
  have : x = 0 := by
    calc x = Ideal.Quotient.mk (Ideal.span {u}) b * (p : 𝓞 F ⧸ Ideal.span {u}) * x := by rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [this, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx


theorem place_sub_int_bounds {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) {s : F} {c : ℤ} {Q H : ℝ}
    (h1 : Q ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house s ≤ Q) :
    Q / 2 ≤ w (s - c) ∧ w (s - c) ≤ H * Q + Q / 2 := by
  have hw : w (s - c) = ‖w.embedding s - (c : ℂ)‖ := by
    rw [← InfinitePlace.norm_embedding_eq, map_sub, map_intCast]
  have hc : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hh := norm_embedding_le_house s w.embedding
  rw [hw]
  constructor
  · have := norm_sub_norm_le (c : ℂ) (w.embedding s)
    rw [norm_sub_rev] at this
    linarith
  · have := norm_sub_le (w.embedding s) (c : ℂ)
    linarith

theorem log_norm_shift_bounds {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {c : ℤ} {Q H : ℕ} (hQ : 0 < Q)
    (h1 : (Q : ℝ) ≤ |(c : ℝ)|) (h2 : |(c : ℝ)| ≤ H * Q) (hs : 2 * house (s : F) ≤ Q) :
    Real.log Q - Real.log 2 ≤ logNorm2 (s - (c : 𝓞 F)) ∧ logNorm2 (s - (c : 𝓞 F)) ≤ Real.log Q + Real.log (2 * H) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hH : (1 : ℝ) ≤ H := by
    by_contra! hH
    nlinarith
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hn : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w ((s : F) - c) ^ w.mult := by
    have e : (s : F) - c = ((s - (c : 𝓞 F) : 𝓞 F) : F) := by simp
    rw [e, InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have hb := fun w : InfinitePlace F => place_sub_int_bounds w h1 h2 hs
  have hProdPowMult : ∀ x : ℝ, ∏ w : InfinitePlace F, x ^ w.mult = x ^ Module.finrank ℚ F := fun x => by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have lo : (Q / 2 : ℝ) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| := by
    rw [hn, ← hProdPowMult]
    gcongr with w
    exact (hb w).1
  have hi : |((Algebra.norm ℤ (s - (c : 𝓞 F)) : ℤ) : ℝ)| ≤ (2 * H * Q : ℝ) ^ Module.finrank ℚ F := by
    rw [hn, ← hProdPowMult]
    gcongr with w
    linarith [(hb w).2]
  unfold logNorm2 ArithmeticCore.integerLogHeight
  constructor
  · rw [le_div_iff₀ hd, ← Real.log_div (by positivity) (by norm_num), mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (lo.trans (le_max_right _ _))
  · rw [div_le_iff₀ hd, ← Real.log_mul (by positivity) (by positivity), mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (max_le (one_le_pow₀ ?_) (by rw [mul_comm (Q : ℝ)]; exact hi))
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith


theorem norm_le_of_boundedBy {A : LocalExpansionData} {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) : norm2 y ≤ R :=
  (grid_bounded_one_iff_integer_step.2 hy).bounded2.norm_le_of_boundedBy R.cast_nonneg A.mass2.le

theorem norm_truncation_le {A : LocalExpansionData} {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) : norm2 y.center2 ≤ R :=
  (Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass2 y).trans (norm_le_of_boundedBy hy)

theorem abs_degree_le {A : LocalExpansionData} {y : A.M.F} {R : ℕ} (hy : LocalModels.IsIntegerStep y R) : |y.mean2| ≤ R :=
  (Filtration2.abs_firstMoment_le_norm_of_mass_one (L := A.M.Sub Unit) A.mass2 y).trans (norm_le_of_boundedBy hy)

theorem neg_weighted_sum_le_of_close {k : ℕ} (t L B : ℝ) (x M : Fin k → ℝ) (hx : ∀ v, |x v - t| ≤ L) (hM : ∀ v, |M v| ≤ B) :
    -∑ v, x v * M v ≤ -t * ∑ v, M v + k * (L * B) := by
  have h : ∀ v, -(x v * M v) ≤ -t * M v + L * B := fun v => by
    have e : x v * M v = t * M v + (x v - t) * M v := by ring
    have := neg_abs_le ((x v - t) * M v)
    rw [abs_mul] at this
    have := mul_le_mul (hx v) (hM v) (abs_nonneg _) ((abs_nonneg _).trans (hx v))
    linarith
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h v
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

theorem tower_error_le (F : Type) [Field F] [NumberField F] (K : ℕ) :
    ∑ j ∈ Finset.range (2 * K), degreeMapError F (j + 2) 1 + ∑ j ∈ Finset.range (2 * K), degreeMapError F (2 * j + 1) j ≤
      60 * (K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ F)) ^ 2 + 8 * K * sizeLogCost (4 * K + 1) := by
  set l := 1 + Real.log (Module.finrank ℚ F) with hlDef
  have hl : 1 ≤ l := by
    have : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg this
    linarith
  have hSizeLogCostNonneg : 0 ≤ sizeLogCost (4 * K + 1) := by
    unfold sizeLogCost
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]))
  have one : ∀ j ∈ Finset.range (2 * K), degreeMapError F (j + 2) 1 + degreeMapError F (2 * j + 1) j ≤
      30 * K * l ^ 2 + 4 * sizeLogCost (4 * K + 1) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have hJAddOneLe : (j : ℝ) + 1 ≤ 2 * K := by exact_mod_cast hj
    have m1 := sizeLogCost_mono (show j + 2 ≤ 4 * K + 1 by omega)
    have hOddIndexBound := sizeLogCost_mono (show 2 * j + 1 ≤ 4 * K + 1 by omega)
    unfold degreeMapError degreeErrorConstant2
    push_cast
    rw [← hlDef]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have a1 := mul_le_mul_of_nonneg_left hJAddOneLe (sq_nonneg l)
    have a2 : l ≤ l ^ 2 := by nlinarith
    have a3 := mul_le_mul_of_nonneg_left a2 (by linarith : (0 : ℝ) ≤ 6 * j + 6)
    have hScaledBound := mul_le_mul_of_nonneg_left hJAddOneLe (by positivity : (0 : ℝ) ≤ 6 * l ^ 2)
    nlinarith
  have := Finset.sum_le_card_nsmul _ _ _ one
  rw [← Finset.sum_add_distrib]
  refine this.trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  nlinarith

theorem size_log_cost_mul_le (K : ℕ) : (K : ℝ) * sizeLogCost (4 * K + 1) ≤ 20 * (K : ℝ) ^ 2 * Real.log (2 * K) := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp
  have h : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2 * (4 * K + 1)) ≤ 4 * Real.log (2 * K) := by
    have : (K : ℝ) ≤ K ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * K + 1)) ≤ Real.log ((2 * K) ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log (2 * K) := by rw [Real.log_pow]; norm_num
  have h₂ : sizeLogCost (4 * K + 1) ≤ 5 * K * (4 * Real.log (2 * K)) := by
    rw [sizeLogCost, show ((4 * K + 1 : ℕ) : ℝ) = 4 * K + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ K)
  nlinarith

theorem coprime_sub {F : Type} [Field F] [NumberField F] {s : 𝓞 F} {q m H : ℕ} {c : ℤ} (hq : q.Prime)
    (hH : H < q) (hc : c ≠ 0) (hAbsLe11 : |c| ≤ H) (hcop : IsCoprime s ((q : 𝓞 F) ^ m))
    (hs : 2 * house (s : F) ≤ (q : ℝ) ^ m) : IsCoprime (s - c * ((q ^ m : ℕ) : 𝓞 F)) (q : 𝓞 F) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have s0 : s = 0 := by
      by_contra h
      have := one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe s) (by simpa using h)
      norm_num at hs
      linarith
    have hCoprimeCQ : IsCoprime c (q : ℤ) := by
      have hab : c.natAbs ≤ H := by rw [Int.abs_eq_natAbs] at hAbsLe11; omega
      have hpos : 0 < c.natAbs := Int.natAbs_pos.2 hc
      have nd : ¬ q ∣ c.natAbs := fun h => by have := Nat.le_of_dvd hpos h; omega
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
      exact ((Nat.Prime.coprime_iff_not_dvd hq).2 nd).symm
    simpa [s0] using (hCoprimeCQ.neg_left.map (Int.castRingHom (𝓞 F)))
  · have h1 : IsCoprime s (q : 𝓞 F) := hcop.of_isCoprime_of_dvd_right (dvd_pow_self _ hm.ne')
    have e : s - c * ((q ^ m : ℕ) : 𝓞 F) = s + (q : 𝓞 F) * (-(c * (q : 𝓞 F) ^ (m - 1))) := by
      rw [show m = m - 1 + 1 by omega]
      push_cast
      rw [pow_succ]
      ring
    rw [e]
    exact h1.add_mul_left_left _

theorem lift_bot (A : LocalExpansionData) (ℓ : Nat.Primes) {ι : Type} [Fintype ι] : A.B.placeImage ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (SubmoduleGrowthTheory.eq_of_le_of_growth_rate_eq SubmoduleGrowthTheory.saturated_bot_growth_rate (A.B.pure2 ℓ ⊥).1 bot_le
    (by rw [(A.B.pure2 ℓ ⊥).2, SubmoduleGrowthTheory.val_bot3, FiniteRankModel.dim_bot])).symm

end ArithmeticReductionEstimates

open ArithmeticReductionEstimates in
theorem arithmetic_reduction_estimates_holds : ArithmeticReductionEstimates := by
  intro hSumAux hSections hDiv hEAux hCardinalityBounds hPeriodAux hReduced A hA
  refine ⟨fun C s Q hs hQ => ⟨(hCardinalityBounds A C s Q hs hQ).1, (hCardinalityBounds A C s Q hs hQ).2.1⟩, ?_, fun C => hReduced A C⟩
  intro k R H N z C q m R' s y hy hyR hYBound hN hcop hAux
  set Q : ℕ := (q : ℕ) ^ m with hQDef
  set n := (A.bracket2 q).nu2 y
  have hQ : 0 < Q := pow_pos q.2.pos m
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQCast : ((Q : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ m := by simp [hQDef]
  have hDigitComboZero : (A.bracket2 q).volume3 n = 0 := ((A.bracket2 q).center_properties y y).2.1
  have hst : A.B.IsStableUnderIntegers q n := hA.1.nu q y hy
  have hHouseNonneg := house_nonneg (s : A.F)
  have hs : ∀ v, s ≠ N v * Q := fun v e => by
    have h1 : house (s : A.F) = |((N v * Q : ℤ) : ℝ)| := by
      have c : (((N v : A.CoordPolynomial) * (Q : A.CoordPolynomial) : A.CoordPolynomial) : A.F) = ((N v * Q : ℤ) : A.F) := by simp
      rw [e, c, house_intCast, Int.cast_abs]
    have h2 : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hQPos] at h1
    rw [← hQCast] at hAux
    nlinarith
  have hCoprimeQ : IsCoprime s (Q : A.CoordPolynomial) := by simpa [hQDef] using hcop
  have hHouseLeQ : house (s : A.F) ≤ Q := by rw [hQCast]; linarith
  have hGenerated : ∀ e, A.B.toEquivariantModel.Generated (C.E.sectionSubmodule e) := fun e => (C.E.word_saturatedFamily_and_sections (fun v => (C.E.fin v).2) e e).2
  obtain ⟨fin, component2, mean, steps, hStepBound⟩ := hCardinalityBounds A C s Q hs hQ
  obtain ⟨𝔓, x, hPMem, hx, tor⟩ := hPeriodAux A C s Q hA hs hQ hCoprimeQ
  have hQNotMem : q ∉ 𝔓 := fun hq => by
    obtain ⟨v, hv⟩ := hPMem q hq
    have hu : s - (N v : A.CoordPolynomial) * (Q : A.CoordPolynomial) ≠ 0 := sub_ne_zero.2 (hs v)
    refine prime_not_dvd_norm_of_coprime q.2 hu ?_ hv
    exact coprime_sub q.2 hYBound (hN v) (C.le v) hcop hAux
  have hsum := hSumAux A q n (vectorJet C s Q) (k * R) hDigitComboZero fin component2
  have hSectionsBound := hSections A C.E q n hDigitComboZero
  have ev := fun j => hEAux A q n s Q j (C.E.sectionSubmodule (j + 1)) 𝔓 hA hst hQ hCoprimeQ hHouseLeQ (hGenerated _) hQNotMem
  have hDivAt := fun j => hDiv A q n s Q j (C.E.sectionSubmodule j) hA hst hQ hCoprimeQ hHouseLeQ (hGenerated _)
  have step : ∀ j : ℕ, -degreeWithLocalHeight A q n ((vectorJet C s Q).step (((k * R : ℕ) : ℝ) - j)) ≤
      degreeWithLocalHeight A q n (C.E.sectionSubmodule j) - degreeWithLocalHeight A q n (C.E.sectionSubmodule (j + 1)) -
      Real.log Q * (FiniteRankModel.size2 (C.E.sectionSubmodule j) - j * FiniteRankModel.size2 ((vectorJet C s Q).step (((k * R : ℕ) : ℝ) - j))) -
      ∑ ℓ ∈ 𝔓, Real.log ℓ * (A.B.opDefect ℓ (LocalModels.evalRow (s, (Q : A.CoordPolynomial)) (j + 1)) (C.E.sectionSubmodule (j + 1))).toReal +
      (degreeMapError A.F (j + 2) 1 + degreeMapError A.F (2 * j + 1) j) := by
    intro j
    have e := ev j
    have d := hDivAt j
    obtain ⟨hk, hi⟩ := steps j
    dsimp only at e
    rw [hk, hi] at e
    linarith
  have A1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * (k * R))) => step j
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at A1
  have hAdjustedDegreeSum : ∑ j ∈ Finset.range (2 * (k * R)), degreeWithLocalHeight A q n (C.E.sectionSubmodule j) -
      ∑ j ∈ Finset.range (2 * (k * R)), degreeWithLocalHeight A q n (C.E.sectionSubmodule (j + 1)) =
      degreeWithLocalHeight A q n (C.E.sectionSubmodule 0) - degreeWithLocalHeight A q n (C.E.sectionSubmodule (2 * (k * R))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_range_sub' _ _
  simp only [Finset.sum_sub_distrib] at hStepBound
  rw [← hsum, hAdjustedDegreeSum, hStepBound] at A1
  have hRadiusEq : C.E.degree2 = k * R := by simp [LocalModels.Data2.degree2, C.range]
  rw [hRadiusEq, C.H_eq_map_weight] at hSectionsBound
  simp only [C.component2, Finset.sum_neg_distrib] at hSectionsBound
  have hInitialDegreeNonpos : degreeWithLocalHeight A q n (C.E.sectionSubmodule 0) ≤ 0 := by
    have d0 := A.dg.nonpos _ (hGenerated 0)
    have hInitialHeightZero : A.B.localHeight q (C.E.sectionSubmodule 0) n = 0 := by
      rw [SubmoduleModel.Sub.eq_of_isEmpty (C.E.sectionSubmodule 0) ⊥, ArithmeticModel2.localHeight, lift_bot, Closed2.heightAt_bot n.pt.2]
    unfold degreeWithLocalHeight
    rw [hInitialHeightZero, mul_zero, add_zero]
    exact d0
  have hFieldBound := tower_error_le A.F (k * R)
  have hProductBound := size_log_cost_mul_le (k * R)
  set f := vectorJet C s Q with hf
  set t := Real.log (Q : ℝ) with ht
  set L := Real.log (2 * (H : ℝ)) with hLDef
  have hK : (((k * R : ℕ)) : ℝ) = k * R := by push_cast; ring
  rw [hK] at hSectionsBound hFieldBound hProductBound
  have hZCondition : ∀ v, LocalModels.IsIntegerStep (z v) R := fun v => by
    have := C.E.int v
    rwa [C.component2, C.range] at this
  have hmf := abs_degree_le component2
  have hShiftedStepBound := norm_truncation_le component2
  rw [hK] at hmf hShiftedStepBound
  have hLNonneg : 0 ≤ L := by
    have := Real.log_natCast_nonneg (2 * H)
    push_cast at this
    exact this
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hRNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hAbsSubLe : ∀ v, |x v - t| ≤ (k + 1) * L := fun v => by
    have hOneLeAbsN : (1 : ℝ) ≤ |(N v : ℝ)| := by exact_mod_cast Int.one_le_abs (hN v)
    have hAbsNLeH : |(N v : ℝ)| ≤ H := by exact_mod_cast C.le v
    have hLogTwoLeL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have h1 : (Q : ℝ) ≤ |((N v * Q : ℤ) : ℝ)| := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hQPos]
      exact le_mul_of_one_le_left hQPos.le hOneLeAbsN
    have h2 : |((N v * Q : ℤ) : ℝ)| ≤ H * Q := by
      rw [Int.cast_mul, abs_mul, Int.cast_natCast, abs_of_pos hQPos]
      exact mul_le_mul_of_nonneg_right hAbsNLeH hQPos.le
    obtain ⟨lo, hi⟩ := log_norm_shift_bounds (s := s) hQ h1 h2 (by rw [hQCast]; exact hAux)
    have cast : s - ((N v * Q : ℤ) : A.CoordPolynomial) = s - (N v : A.CoordPolynomial) * (Q : A.CoordPolynomial) := by push_cast; ring
    rw [cast] at lo hi
    obtain ⟨x1, hXUpper⟩ := hx v
    have := mul_nonneg hKNonneg hLNonneg
    rw [abs_le]
    constructor <;> linarith
  have hM : ∀ v, |(k * R + f.mean2) * (R - (z v).mean2) - norm2 f.center2 * norm2 (z v).center2| ≤ 5 * (k * R) * R :=
    fun v => by
    have a1 : |k * R + f.mean2| ≤ 2 * (k * R) := (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
    have a2 : |R - (z v).mean2| ≤ 2 * R := (abs_sub _ _).trans (by rw [abs_of_nonneg hRNonneg]; linarith [abs_degree_le (hZCondition v)])
    have a3 := norm_truncation_le (hZCondition v)
    have p1 := mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    have p2 := mul_le_mul hShiftedStepBound a3 (normOf_nonneg _) (by positivity)
    have hNormProdNonneg := mul_nonneg (normOf_nonneg f.center2) (normOf_nonneg (z v).center2)
    rw [← abs_mul] at p1
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hNormProdNonneg]
    linarith
  have key := neg_weighted_sum_le_of_close t ((k + 1) * L) (5 * (k * R) * R) x
    (fun v => (k * R + f.mean2) * (R - (z v).mean2) - norm2 f.center2 * norm2 (z v).center2) hAbsSubLe hM
  have hMomentSumEq : ∑ v, ((k * R + f.mean2) * (R - (z v).mean2) - norm2 f.center2 * norm2 (z v).center2) =
      (k * R + f.mean2) * (k * R - f.mean2) - norm2 f.center2 * ∑ v, norm2 (z v).center2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
  rw [hMomentSumEq] at key
  have hFBound := Filtration2.normOf_truncation_sq (L := A.M.Sub Unit) A.mass2 f
  have alg : -t * (norm2 f ^ 2 - (k * R) ^ 2) - t * ((k * R + f.mean2) * (k * R - f.mean2) -
      norm2 f.center2 * ∑ v, norm2 (z v).center2) = t * (norm2 f.center2 * (∑ v, norm2 (z v).center2 - norm2 f.center2)) := by
    rw [show norm2 f ^ 2 = norm2 f.center2 ^ 2 + f.mean2 ^ 2 by linarith]
    ring
  have hTEqMulLog : t = m * Real.log (q : ℕ) := by rw [ht, hQCast, Real.log_pow]
  have hKSqLeCube : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rcases k.eq_zero_or_pos with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      exact pow_le_pow_right₀ this (by norm_num)
  have hmid : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) ≤ 10 * (k ^ 3 * R ^ 2 * L) := by
    have := mul_nonneg (sub_nonneg.2 hKSqLeCube) (mul_nonneg (sq_nonneg (R : ℝ)) hLNonneg)
    have e : (k : ℝ) * ((k + 1) * L * (5 * (k * R) * R)) = 5 * (k ^ 3 * R ^ 2 * L) + 5 * (k ^ 2 * R ^ 2 * L) := by ring
    linarith
  have hLogProductNonneg : 0 ≤ Real.log (2 * k * R) := by
    have := Real.log_natCast_nonneg (2 * k * R)
    push_cast at this
    exact this
  have hHK : ((k : ℝ) * R) ^ 2 * Real.log (2 * H * (k * R)) ≤ k ^ 3 * R ^ 2 * L +
      ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by
    rcases Nat.eq_zero_or_pos (k * R) with h0 | h1
    · have : (k : ℝ) * R = 0 := by exact_mod_cast h0
      have h3 := mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 3 * R ^ 2) hLNonneg
      rw [this]
      linarith
    · have hOneLeK : 1 ≤ k := Nat.pos_of_ne_zero fun e => by simp [e] at h1
      have hH : (1 : ℝ) ≤ H := by
        have h3 : (1 : ℤ) ≤ H := (Int.one_le_abs (hN ⟨0, hOneLeK⟩)).trans (C.le ⟨0, hOneLeK⟩)
        exact_mod_cast h3
      have hKr : (1 : ℝ) ≤ k * R := by exact_mod_cast h1
      have e : Real.log (2 * H * (k * R)) = L + Real.log (k   * R) := by
        rw [hLDef, Real.log_mul (by positivity) (by positivity)]
      have e2 : Real.log ((k : ℝ) * R) ≤ Real.log (2 * k *    R) := Real.log_le_log (by positivity) (by linarith)
      have := mul_le_mul_of_nonneg_left hKSqLeCube (mul_nonneg (sq_nonneg (R : ℝ)) hLNonneg)
      rw [e]
      have := mul_le_mul_of_nonneg_left e2 (sq_nonneg ((k     : ℝ) * R))
      linarith
  have hEvalErrorNonneg : 0 ≤ evaluationError 2000 k R H := by unfold evaluationError; positivity
  have hErrorLeScaled : evaluationError 2000 k R H ≤ (k + 1) * evaluationError 2000 k R H := le_mul_of_one_le_left hEvalErrorNonneg (by linarith)
  have hCubeTermNonneg : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  have hsq : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * k * R) := by positivity
  have hdl : 0 ≤ ((k : ℝ) * R) ^ 2 * degreeLogConstant A.F := by unfold degreeLogConstant; positivity
  have hErrorExpansion : evaluationError 2000 k R H = 2000 * ((k : ℝ) ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * k * R)) := by
    unfold evaluationError; ring
  have hFieldTermEq : ((k : ℝ) * R) ^ 2 * degreeLogConstant A.F = 100 * ((k : ℝ) ^ 2 * R ^ 2 * (1 + Real.log (Module.finrank ℚ A.F)) ^ 2) := by
    unfold degreeLogConstant; ring
  rw [show (2 : ℝ) * (k * R) = 2 * k * R by ring] at hProductBound
  rw [← hTEqMulLog]
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
