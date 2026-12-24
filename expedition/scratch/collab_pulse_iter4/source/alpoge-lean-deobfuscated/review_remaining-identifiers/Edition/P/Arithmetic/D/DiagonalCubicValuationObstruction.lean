/- Reading edition
Uses incompatible square and cube valuations to show that a nontrivial solution forces a
square upper bound on the valuation of t⁶ − 1.
-/

import P.Arithmetic.A.AuxiliaryParameterEstimateAssemblyPart5

namespace ArithmeticCore.DiagonalCubicParameters.CubicValuationObstruction

variable {F : Type} [Field F] (O : ValuationSubring F) {T : F}

theorem both_zero_of_nonpower_ratio {n : ℕ} (hn : n ≠ 0) {c : O.ValueGroup}
    (hc : ∀ w : F, O.valuation w ^ n ≠ c)
    {p q : F} (h : O.valuation p ^ n = c * O.valuation q ^ n) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp [hn] at h
    exact ⟨h, rfl⟩
  · refine absurd ?_ (hc (p / q))
    have hq' : O.valuation q ^ n ≠ 0 := pow_ne_zero n ((Valuation.ne_zero_iff _).mpr hq)
    apply mul_right_cancel₀ hq'
    have key : (p / q) ^ n * q ^ n = p ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hq)]
    have := congrArg O.valuation key
    simp only [map_mul, map_pow] at this
    rw [this, h]

theorem valuation_sq_ne_of_square_gap (hValLtOne24 : O.valuation T < 1)
    (H : ∀ ξ, O.valuation ξ < 1 → O.valuation ξ ^ 2 < O.valuation T) (w : F) :
    O.valuation w ^ 2 ≠ O.valuation T := by
  intro h
  have hw : O.valuation w < 1 := by
    by_contra hw
    have h1 : O.valuation w ^ 2 < 1 := by rw [h]; exact hValLtOne24
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hw)))
  exact (H w hw).ne h

theorem valuation_cube_ne_of_square_bound (hValLtOne24 : O.valuation T < 1)
    (H : ∀ ξ, O.valuation ξ < 1 → O.valuation ξ ^ 2 < O.valuation T) (w : F) :
    O.valuation w ^ 3 ≠ O.valuation T := by
  intro h
  have hw : O.valuation w < 1 := by
    by_contra hw
    have h1 : O.valuation w ^ 3 < 1 := by rw [h]; exact hValLtOne24
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hw)))
  have h2 := H w hw
  rw [← h, show O.valuation w ^ 3 = O.valuation w ^ 2 * O.valuation w from pow_succ _ _] at h2
  exact absurd (mul_le_of_le_one_right' hw.le) (not_le.mpr h2)

theorem valuation_cube_ne_sq_of_square_gap (hT : T ≠ 0) (hValLtOne24 : O.valuation T < 1)
    (H : ∀ ξ, O.valuation ξ < 1 → O.valuation ξ ^ 2 < O.valuation T) (w : F) :
    O.valuation w ^ 3 ≠ O.valuation T ^ 2 := by
  intro h
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
    exact pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hT) h.symm
  apply valuation_cube_ne_of_square_bound O hValLtOne24 H (T / w)
  have key : (T / w) ^ 3 * w ^ 3 = T * T ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hw)]
    ring
  have := congrArg O.valuation key
  simp only [map_mul, map_pow] at this
  rw [← h] at this
  exact mul_right_cancel₀ (pow_ne_zero 3 ((Valuation.ne_zero_iff _).mpr hw)) this

theorem all_zero_of_sum_zero_of_distinct_valuations {p q r : F} (hpq : O.valuation p = O.valuation q → p = 0 ∧ q = 0)
    (hqr : O.valuation q = O.valuation r → q = 0 ∧ r = 0)
    (hpr : O.valuation p = O.valuation r → p = 0 ∧ r = 0) (h : p + q + r = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have hs : O.valuation (p + q) = O.valuation r := by
    rw [show p + q = -r by linear_combination h, Valuation.map_neg]
  have hmax : O.valuation (p + q) = max (O.valuation p) (O.valuation q) := by
    by_cases hWitness : O.valuation p = O.valuation q
    · obtain ⟨rfl, rfl⟩ := hpq hWitness
      simp
    · exact Valuation.map_add_of_distinct_val _ hWitness
  rcases max_choice (O.valuation p) (O.valuation q) with hm | hm
  · obtain ⟨hp, hr⟩ := hpr (by rw [← hm, ← hmax, hs])
    exact ⟨hp, by linear_combination h - hp - hr, hr⟩
  · obtain ⟨hq, hr⟩ := hqr (by rw [← hm, ← hmax, hs])
    exact ⟨by linear_combination h - hq - hr, hq, hr⟩

theorem valuation_quadratic_form_eq_max (hsq : ∀ w : F, O.valuation w ^ 2 ≠ O.valuation T) {u v c : F}
    (hc : O.valuation c = 1) (huv : u ≠ 0 ∨ v ≠ 0) :
    O.valuation (u ^ 2 + c * T * v ^ 2) =
      max (O.valuation u ^ 2) (O.valuation T * O.valuation v ^ 2) := by
  have hValSquaresNe : O.valuation (u ^ 2) ≠ O.valuation (c * T * v ^ 2) := by
    simp only [map_mul, map_pow, hc, one_mul]
    intro h
    obtain ⟨hu, hWitness⟩ := both_zero_of_nonpower_ratio O two_ne_zero hsq h
    exact huv.elim (· hu) (· hWitness)
  rw [Valuation.map_add_of_distinct_val _ hValSquaresNe]
  simp only [map_mul, map_pow, hc, one_mul]

end ArithmeticCore.DiagonalCubicParameters.CubicValuationObstruction

namespace ArithmeticCore.DiagonalCubicParameters

open CubicValuationObstruction in
theorem solution_valuation_square_bound : SolutionValuationSquareBound := by
  intro F _ O t u v x y z htAux huv hxyz heq hValLtOne24
  obtain ⟨T, hTEq⟩ : ∃ T : F, T = t ^ 6 - 1 := ⟨_, rfl⟩
  rw [← hTEq] at hValLtOne24 ⊢
  by_cases hT : T = 0
  · exact ⟨0, by simp, by simp [hT]⟩
  by_contra hcon
  push Not at hcon
  have h2 : O.valuation 2 ≤ 1 := by
    have := O.valuation.map_add 1 1
    rwa [one_add_one_eq_two, map_one, max_self] at this
  have h3 : O.valuation 3 ≤ 1 := by
    have := O.valuation.map_add 2 1
    rwa [map_one, max_eq_right h2, show (2 : F) + 1 = 3 by norm_num] at this
  have h23 : O.valuation 2 * O.valuation 3 = 1 := by
    rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, htAux]
  have hV2 : O.valuation 2 = 1 :=
    le_antisymm h2 (h23 ▸ mul_le_of_le_one_right' h3)
  have hV3 : O.valuation 3 = 1 :=
    le_antisymm h3 (h23 ▸ mul_le_of_le_one_left' h2)
  have hsq := valuation_sq_ne_of_square_gap O hValLtOne24 hcon
  have hContradictionAux := valuation_cube_ne_of_square_bound O hValLtOne24 hcon
  have hValuationAux := valuation_cube_ne_sq_of_square_gap O hT hValLtOne24 hcon
  obtain ⟨a, haEqMax⟩ : ∃ a, a = max (O.valuation u ^ 2) (O.valuation T * O.valuation v ^ 2) :=
    ⟨_, rfl⟩
  have ha : a ≠ 0 := by
    rcases huv with hu | hWitness
    · rw [haEqMax]
      exact ((zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hu))).trans_le
        (le_max_left _ _)).ne'
    · rw [haEqMax]
      exact ((zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr hT)
        (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hWitness)))).trans_le (le_max_right _ _)).ne'
  have e : sexticDiagonalCubic t u v x y z = (u ^ 2 + 1 * T * v ^ 2) * x ^ 3 + T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3 +
      T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3 := by
    rw [hTEq]
    unfold sexticDiagonalCubic
    ring
  have hP1 : O.valuation ((u ^ 2 + 1 * T * v ^ 2) * x ^ 3) = a * O.valuation x ^ 3 := by
    rw [map_mul, valuation_quadratic_form_eq_max O hsq (map_one _) huv, map_pow, ← haEqMax]
  have hP2 : O.valuation (T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3) =
      a * (O.valuation T * O.valuation y ^ 3) := by
    rw [map_mul, map_mul, valuation_quadratic_form_eq_max O hsq hV2 huv, map_pow, ← haEqMax]
    ac_rfl
  have hValProductEq : O.valuation (T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3) =
      a * (O.valuation T * (O.valuation T * O.valuation z ^ 3)) := by
    rw [map_mul, map_mul, valuation_quadratic_form_eq_max O hsq hV3 huv, map_pow, map_pow, ← haEqMax, sq]
    ac_rfl
  have hValTNeZero : O.valuation T ≠ 0 := (Valuation.ne_zero_iff _).mpr hT
  have hpq : O.valuation ((u ^ 2 + 1 * T * v ^ 2) * x ^ 3) =
      O.valuation (T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3) →
      (u ^ 2 + 1 * T * v ^ 2) * x ^ 3 = 0 ∧ T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3 = 0 := by
    intro h
    rw [hP1, hP2] at h
    obtain ⟨hx, hy⟩ := both_zero_of_nonpower_ratio O three_ne_zero hContradictionAux (mul_left_cancel₀ ha h)
    simp [hx, hy]
  have hqr : O.valuation (T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3) =
      O.valuation (T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3) →
      T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3 = 0 ∧ T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3 = 0 := by
    intro h
    rw [hP2, hValProductEq] at h
    obtain ⟨hy, hz⟩ :=
      both_zero_of_nonpower_ratio O three_ne_zero hContradictionAux (mul_left_cancel₀ hValTNeZero (mul_left_cancel₀ ha h))
    simp [hy, hz]
  have hpr : O.valuation ((u ^ 2 + 1 * T * v ^ 2) * x ^ 3) =
      O.valuation (T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3) →
      (u ^ 2 + 1 * T * v ^ 2) * x ^ 3 = 0 ∧ T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3 = 0 := by
    intro h
    rw [hP1, hValProductEq] at h
    obtain ⟨hx, hz⟩ := both_zero_of_nonpower_ratio O three_ne_zero hValuationAux
      ((mul_left_cancel₀ ha h).trans (by rw [sq, mul_assoc]))
    simp [hx, hz]
  obtain ⟨h1, h2', hRemainingEq⟩ := all_zero_of_sum_zero_of_distinct_valuations O hpq hqr hpr (e ▸ heq)
  have hx : x = 0 := by
    have := congrArg O.valuation h1
    rw [hP1, map_zero] at this
    simpa [ha] using this
  have hy : y = 0 := by
    have := congrArg O.valuation h2'
    rw [hP2, map_zero] at this
    simpa [ha, hT] using this
  have hz : z = 0 := by
    have := congrArg O.valuation hRemainingEq
    rw [hValProductEq, map_zero] at this
    simpa [ha, hT] using this
  rcases hxyz with h | h | h
  · exact h hx
  · exact h hy
  · exact h hz

end ArithmeticCore.DiagonalCubicParameters
