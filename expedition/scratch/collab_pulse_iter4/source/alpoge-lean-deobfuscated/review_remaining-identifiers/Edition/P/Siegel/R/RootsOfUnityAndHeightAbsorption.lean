/- Reading edition
Shows integers coprime to a residue characteristic are valuation units, primitive
exponential roots of unity satisfy zⁿ = 1, and a self-referential height inequality
absorbs into an explicit bound.
-/

import P.Siegel.R.RamificationHeightStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)

theorem rootsOfUnity_eq_of_close {F : Type} [Field F] (O : ValuationSubring F) {n : ℕ} (hn : O.valuation (n : F) = 1) {a b : F}
    (ha : a ^ n = 1) (hb : b ^ n = 1) (h : O.valuation (a - b) < 1) : a = b := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have vb : O.valuation b = 1 := by
    have := congrArg O.valuation hb
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  have exists_injective_family_of_distinct_fibers : b ≠ 0 := by rintro rfl; simp at vb
  by_contra hNonzero
  set η := a / b with hη
  have hEtaNeOne : η ≠ 1 := fun e => hNonzero (by rwa [hη, div_eq_one_iff_eq exists_injective_family_of_distinct_fibers] at e)
  have hEtaPow : η ^ n = 1 := by rw [hη, div_pow, ha, hb, div_one]
  have hEtaVal : O.valuation η = 1 := by rw [hη, map_div₀, va, vb, div_one]
  have v1 : O.valuation (η - 1) < 1 := by
    have : η - 1 = (a - b) / b := by rw [hη]; field_simp
    rw [this, map_div₀, vb, div_one]; exact h
  have hValPowLt : ∀ i : ℕ, O.valuation (η ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) := by ring
      rw [this]
      refine O.valuation.map_add_lt ?_ v1
      rw [map_mul, hEtaVal, one_mul]; exact ih
  have s0 : ∑ i ∈ Finset.range n, η ^ i = 0 := by
    have := mul_geom_sum η n
    rw [hEtaPow, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hEtaNeOne)
  have : ∑ i ∈ Finset.range n, (η ^ i - 1) = -(n : F) := by
    rw [Finset.sum_sub_distrib, s0]; simp
  have h2 := O.valuation.map_sum_lt (s := Finset.range n) (f := fun i => η ^ i - 1) one_ne_zero fun i _ => hValPowLt i
  rw [this, Valuation.map_neg, hn] at h2
  exact lt_irrefl _ h2

theorem valuation_natCast_eq_one_of_coprime3 {F : Type} [Field F] (O : ValuationSubring F) {p n : ℕ} (hp : O.valuation (p : F) < 1)
    (h : p.Coprime n) : O.valuation (n : F) = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O n)) (not_lt.1 fun hn => ?_)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e' : (a : F) * p + b * n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → F) e
  have h1 : ∀ (c : ℤ) (x : F), O.valuation x < 1 → O.valuation ((c : F) * x) < 1 := fun c x hx => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O c))) hx
  have := O.valuation.map_add_lt (h1 a _ hp) (h1 b _ hn)
  rw [e', map_one] at this
  exact lt_irrefl _ this

theorem exp_inv_pow_eq_one {n : ℕ} (hn : n ≠ 0) : ex (1 / (n : ℂ)) ^ n = 1 := by
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [ex, ← Complex.exp_nat_mul]
  have e : (n : ℂ) * (2 * Real.pi * I * (1 / n)) = 2 * Real.pi * I := by field_simp
  rw [e, Complex.exp_two_pi_mul_I]

theorem IsInertiaOnAlgebraic.perm_apply_eq_of_fixes_torsion {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {n : ℕ} (hn : O.valuation (n : ℂ) = 1) {a : ℂ}
    (ha : a ^ n = 1) : σ a = a := by
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have va : O.valuation a = 1 := by
    have := congrArg O.valuation ha
    rw [map_pow, map_one] at this
    exact (pow_eq_one_iff_of_nonneg zero_le' n0).1 this
  refine rootsOfUnity_eq_of_close O hn (by rw [← map_pow, ha, map_one]) ha (h a ?_ ((O.valuation_le_one_iff _).1 va.le))
  exact (IsIntegral.of_pow (Nat.pos_of_ne_zero n0) (by rw [ha]; exact isIntegral_one)).isAlgebraic

theorem height_le_of_self_bound {h hAPos6 D1 D2 C extraTerm3 A s : ℝ} (h0 : 0 ≤ h) (hCoeffNonneg10 : 0 ≤ hAPos6) (d1 : 1 ≤ D1) (d2 : 1 ≤ D2) (hC : 0 ≤ C) (hP : 0 ≤ extraTerm3)
    (hA : A = 2 * (hAPos6 + 1) * (D1 * D2)) (h1 : h ≤ hAPos6 * D1 * (1 + D2 * s)) (hs : s ≤ C + (h / A + extraTerm3)) :
    h ≤ A * (1 + C + extraTerm3) := by
  have hProdPos : 0 < D1 * D2 := by positivity
  have Apos : 0 < A := by rw [hA]; positivity
  have e : A * (h / A) = h := by field_simp
  have q0 : 0 ≤ h / A := by positivity
  have a1 : hAPos6 * D1 * (1 + D2 * s) ≤ hAPos6 * D1 * (D2 * (1 + C + (h / A + extraTerm3))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ D2)]
  have a2 : 2 * (hAPos6 * D1 * (D2 * (1 + C + (h / A + extraTerm3)))) ≤ A * (1 + C + (h / A + extraTerm3)) := by
    have : 0 ≤ D1 * D2 * (1 + C + (h / A + extraTerm3)) := by positivity
    calc _ = 2 * hAPos6 * (D1 * D2 * (1 + C + (h / A + extraTerm3))) := by ring
      _ ≤ 2 * (hAPos6 + 1) * (D1 * D2 * (1 + C + (h / A + extraTerm3))) := by nlinarith
      _ = 2 * (hAPos6 + 1) * (D1 * D2) * (1 + C + (h / A + extraTerm3)) := by ring
      _ = _ := by rw [← hA]
  nlinarith

theorem height_bound4 : FinalTheoremReduction := by
  intro hQ hG hE hS hD hAux hExistsConst3 hF hL g
  obtain ⟨boundQ, p1, hQ⟩ := hQ g
  obtain ⟨M2, p2, hG⟩ := hG g
  obtain ⟨boundE, hBoundEPos, hE⟩ := hE g
  obtain ⟨boundS, hBoundSPos, hS⟩ := hS g
  refine ⟨16 * boundQ * M2 * boundE * boundS, by positivity, fun M M0 hM => ?_⟩
  have hSixteenDvd : 16 ∣ M := Dvd.dvd.trans ⟨boundQ * M2 * boundE * boundS, by ring⟩ hM
  have hQ := hQ M M0 (Dvd.dvd.trans ⟨16 * M2 * boundE * boundS, by ring⟩ hM)
  have lv : logT g M := ⟨hSixteenDvd, hQ, hG M M0 (Dvd.dvd.trans ⟨16 * boundQ * boundE * boundS, by ring⟩ hM),
    hE M M0 (Dvd.dvd.trans ⟨16 * boundQ * M2 * boundS, by ring⟩ hM)⟩
  obtain ⟨hAPos6, B, hS⟩ := hS M M0 (Dvd.dvd.trans ⟨16 * boundQ * M2 * boundE, by ring⟩ hM)
  obtain ⟨dWitness, hD⟩ := hD
  obtain ⟨c, hExistsConst3⟩ := hExistsConst3 g M lv
  obtain ⟨C, hC⟩ := exists_nat_ge (∑ p ∈ Finset.range (M + 1), Real.log p)
  refine ⟨2 * ((hAPos6 + 2 + (B + dWitness)) * (c + C + 2)), fun τ k N hN ⟨𝔥, hHMem, hden⟩ => ?_⟩
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.ratIndicator τ hN.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : thetaConstantAtLevel M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : ComplexSubfield := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (valueRatio M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [hN.2.2.1, hN.2.2.2 _ _])
  haveI := hN.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have hFinrankLe : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have hCoordMem : ∀ i, valueRatio M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have hK0Prop : Support2 M k₀ τ := ⟨hN.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : valueRatio M c' τ i = valueRatio M c₀ τ i / valueRatio M c₀ τ c' := by
      simp only [valueRatio]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (hCoordMem _) (hCoordMem _)⟩
  set y : LayeredIndex g M → k₀ := fun i => ⟨_, hCoordMem i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have hNGeOne : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have hFinrankGeOne : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans hFinrankLe
  have hFinrankAddLe : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have hLogLeW : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have hWLeN : W ≤ n := Nat.le_ceil W
  have hNLeWSq : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have hTwoLeN : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have hDLeN : d ≤ n := hFinrankLe.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (hAPos6 + 2 + (B + dWitness)) with hP
  have hNSqLeP : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have hTwoNLe : 2 * n ≤ P := by nlinarith
  have AP : 2 * (hAPos6 + 1) * (d ^ B * d ^ dWitness) ≤ P := by
    rw [hP, pow_add n (hAPos6 + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left hDLeN _)
    have := Nat.lt_two_pow_self (n := hAPos6 + 1)
    calc 2 * (hAPos6 + 1) ≤ 2 ^ (hAPos6 + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left hTwoLeN _
  have hNLePow : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hTwoNLe)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have hTwoLeP : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((hAPos6 + 2 + (B + dWitness)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) hNLeWSq _
  classical
  rcases hExistsConst3 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) hK0Prop n0
    (fun _ => rfl) hHMem hden (by omega) (by positivity) AP (by omega) hNLePow (fun p hp => by
      obtain ⟨hp, hpNotDvd⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, hNonzero⟩ := hAux k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, hpNotDvd, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have hpCoprimeM : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 hpNotDvd
      have hpCoprime : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (hpCoprimeM.coprime_dvd_right (Dvd.dvd.trans (by norm_num) hSixteenDvd)) (hpCoprimeM.pow_right 2)
      have hz := hI.perm_apply_eq_of_fixes_torsion (valuation_natCast_eq_one_of_coprime3 O hO hpCoprime) (exp_inv_pow_eq_one (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine hNonzero (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, hNonzero, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, hNonzero, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have hDGeOne : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y hK0Prop n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := height_le_of_self_bound (Height.logHeight_nonneg y) (Nat.cast_nonneg hAPos6) (one_le_pow₀ hDGeOne) (one_le_pow₀ hDGeOne)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (hAPos6 + 1) * (d ^ B * d ^ dWitness) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have hPowCLe : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have hPowSmallLe : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have exists_injective_family_of_distinct_fibers : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have hyNeZero : y ≠ 0 := fun e => by
      have := congrArg (fun f : LayeredIndex g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, valueRatio, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y hyNeZero
    refine ⟨by positivity, s / thetaConstantAtLevel M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / thetaConstantAtLevel M τ c₀ * thetaConstantAtLevel M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, valueRatio, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end Siegel2.uniformHeightOrSubspace
