import PCurvature.Hull.Discs.Digits
import PCurvature.Hull.Discs.Pascal

namespace PCurvatureTheory.Hull.Discs
open Polynomial Finset NumberField Real
open scoped Matrix

variable {F : Type} [Field F] [NumberField F] {D a ρ : F} {M n k : ℕ} {ε : ℝ}

theorem le_exp (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

theorem pow_le_exp {x : ℝ} (hx : 0 ≤ x) (h : k ≤ n) : x ^ k ≤ exp (x * n) :=
  (pow_le_pow_left₀ hx (le_exp x) k).trans (by rw [← exp_nat_mul, mul_comm]; gcongr)

theorem exists_denominator {S : Set F} (hS : S.Finite) : ∃ D : ℕ, 0 < D ∧ ∀ x ∈ S, IsIntegral ℤ (D * x) := by
  have : Algebra.IsAlgebraic ℤ F := IsFractionRing.comap_isAlgebraic_iff.2 (inferInstance : Algebra.IsAlgebraic ℚ F)
  obtain ⟨y, hy, h⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ hS.toFinset
  refine ⟨y.natAbs, by omega, fun x hx => ?_⟩
  have := h x (by simpa)
  obtain ⟨n, rfl | rfl⟩ := y.eq_nat_or_neg
  · simpa using this
  · simpa using this.neg

theorem coeff_aff (ha : IsIntegral ℤ (D * a)) (hρ : IsIntegral ℤ (D * ρ)) (p q : ℕ) :
    IsIntegral ℤ (D ^ p * ((C a + C ρ * X) ^ p).coeff q) ∧ house (((C a + C ρ * X) ^ p).coeff q) ≤ (house a + house ρ) ^ p := by
  have := house_nonneg a
  have := house_nonneg ρ
  induction p generalizing q with
  | zero => by_cases h : q = 0 <;> simp [coeff_one, h, isIntegral_one, isIntegral_zero, house_one, house_zero]
  | succ p ih =>
    simp only [pow_succ' _ p, add_mul, mul_assoc, coeff_add, coeff_C_mul]
    generalize (C a + C ρ * X) ^ p = f at ih
    have h : IsIntegral ℤ (D ^ p * (X * f).coeff q) ∧ house ((X * f).coeff q) ≤ (house a + house ρ) ^ p := by
      cases q
      · simp [isIntegral_zero, house_zero]; positivity
      · simpa using ih _
    refine ⟨by convert (ha.mul (ih q).1).add (hρ.mul h.1) using 1; ring, ?_⟩
    grw [house_add_le, house_mul_le, house_mul_le, (ih q).2, h.2]

theorem digits_aff (hD : IsIntegral ℤ D) (ha : IsIntegral ℤ (D * a)) (hρ : IsIntegral ℤ (D * ρ)) :
    Digits (D ^ n) (exp ((1 + (house a + house ρ)) * n)) (aff n a ρ) := by
  refine (Digits.of_house_le (exp_pos ((house a + house ρ) * n)).le fun q p => ⟨?_, ?_⟩).mono ?_
  · rw [← pow_sub_mul_pow D p.2.le, mul_assoc]
    exact (hD.pow _).mul (coeff_aff ha hρ p q).1
  · exact (coeff_aff ha hρ p q).2.trans (pow_le_exp (add_nonneg (house_nonneg a) (house_nonneg ρ)) p.2.le)
  · grw [Fintype.card_fin, one_add_mul, exp_add, ← le_exp n]

theorem digits_rem (hD : IsIntegral ℤ D) (ha : IsIntegral ℤ (D * a)) : Digits ((D ^ 2) ^ M) (exp ((2 * house a + 4) * M)) (rem M a n) := by
  have h0 : Digits 1 1 (rem M (0 : F) n) := rem_zero (F := F) ▸ .diagonal zero_le_one fun q => by
    split_ifs <;> simp [isIntegral_one, isIntegral_zero, house_one, house_zero]
  convert (digits_aff (a := -a) (ρ := 1) hD (by simpa using ha.neg) (by simpa)).mul (h0.mul (digits_aff (ρ := 1) hD ha (by simpa))) using 1
  · ring
  · rw [one_mul, ← exp_add, house_neg, house_one]; congr 1; ring
  · simpa using rem_eq (M := M) (n := n) (a := a) (b := 0) one_ne_zero

theorem digits_boole {κ κ' : Type} [Fintype κ] (P : κ' → κ → Prop) [DecidableRel P] (h : ∀ q p p', P q p → P q p' → p = p') :
    Digits (1 : F) 1 (.of fun q p => if P q p then 1 else 0) := by
  refine ⟨zero_le_one, fun q p => by by_cases h : P q p <;> simp [h, isIntegral_one, isIntegral_zero], fun q => ?_⟩
  simpa [apply_ite house, house_zero, house_one, card_le_one] using fun p hp p' => h q p p' hp

theorem digits_shift : Digits (1 : F) 1 (shift M n k) := by
  simpa only [shift, cols, coeff_X_pow] using digits_boole (F := F) (fun (q : Fin M) (p : Fin n) => q = k + p) (by omega)

theorem digits_transpose : Digits (1 : F) 1 (shift M n k)ᵀ := by
  simp only [shift, cols, coeff_X_pow]
  exact digits_boole (fun (p : Fin n) (q : Fin M) => q = k + p) (by omega)

theorem abs_choose_le {t u : ℝ} (ht : 1 ≤ t) (hu : 0 ≤ u) (h : t + u ≤ t * u) (e : ℕ) (j : ℤ) :
    |((Ring.choose j e : ℤ) : ℝ)| ≤ t ^ j.natAbs * u ^ e := by
  induction e generalizing j with
  | zero => simpa using one_le_pow₀ ht
  | succ e he =>
    induction j using Int.induction_on with
    | zero => simp; positivity
    | succ j ih =>
      grw [Ring.choose_succ_succ, Int.cast_add, abs_add_le, he, ih, show (j + 1 : ℤ).natAbs = j + 1 by omega, Int.natAbs_natCast]
      have : 0 ≤ t ^ j * u ^ e * (t * u - 1 - u) := mul_nonneg (by positivity) (by linarith)
      linear_combination this
    | pred j ih =>
      have := Ring.choose_succ_succ (-j - 1 : ℤ) e
      rw [sub_add_cancel] at this
      grw [eq_sub_of_add_eq' this.symm, Int.cast_sub, abs_sub, he, ih, show (-j - 1 : ℤ).natAbs = j + 1 by omega, Int.natAbs_neg, Int.natAbs_natCast]
      have : 0 ≤ t ^ j * u ^ e * (t * u - t - u) := mul_nonneg (by positivity) (by linarith)
      linear_combination this

theorem coeff_power (hε : 0 < ε) : ∃ c ≥ (0 : ℝ), ∀ (n q : ℕ) (j : ℤ),
    IsIntegral ℤ ((power n j : F[X]).coeff q) ∧ house ((power n j : F[X]).coeff q) ≤ exp (ε * j.natAbs + c * n) := by
  have ht := one_lt_exp_iff.2 hε
  obtain ⟨u, hu, h⟩ : ∃ u ≥ (0 : ℝ), exp ε + u ≤ exp ε * u :=
    ⟨exp ε / (exp ε - 1), div_nonneg (exp_pos ε).le (by linarith), by linarith [div_mul_cancel₀ (exp ε) (sub_pos.2 ht).ne']⟩
  have hc (e q : ℕ) : IsIntegral ℤ (((X - 1 : F[X]) ^ e).coeff q) ∧ house (((X - 1 : F[X]) ^ e).coeff q) ≤ 2 ^ e := by
    simpa [house_neg, house_one, neg_add_eq_sub, one_add_one_eq_two] using
      coeff_aff (D := (1 : F)) (a := -1) (ρ := 1) (by simpa using isIntegral_one.neg) (by simpa using isIntegral_one) e q
  refine ⟨1 + u * 2, by positivity, fun n q j => ?_⟩
  simp only [power, finsetSum_coeff, coeff_C_mul]
  refine ⟨.sum _ fun e _ => .mul isIntegral_algebraMap (hc e q).1, (house_sum_le_sum_house _ _).trans ?_⟩
  refine (sum_le_card_nsmul _ _ (exp ε ^ j.natAbs * exp (u * 2 * n)) fun e he => ?_).trans ?_
  · grw [house_mul_le, house_intCast, Int.cast_abs, (hc e q).2, abs_choose_le ht.le hu h, mul_assoc, ← mul_pow,
      pow_le_exp (x := u * 2) (by positivity) (mem_range.1 he).le]
  · rw [card_range, nsmul_eq_mul, one_add_mul, exp_add, exp_add, mul_comm ε, exp_nat_mul, mul_left_comm]
    gcongr; exact le_exp _

theorem digits_turn (hε : 0 < ε) : ∃ c ≥ (0 : ℝ), ∀ (n : ℕ) (j : ℤ), Digits (1 : F) (exp (ε * j.natAbs + c * n)) (turn n j) := by
  obtain ⟨c, hc, h⟩ := coeff_power (F := F) hε
  refine ⟨1 + ε + c, by positivity, fun n j => (Digits.of_house_le (exp_pos (ε * (j.natAbs + n : ℕ) + c * n)).le fun q p => ?_).mono ?_⟩
  · exact ⟨isIntegral_one.mul (h n q _).1, (h n q _).2.trans (by gcongr; omega)⟩
  · grw [le_exp (Fintype.card _), ← exp_add, Fintype.card_fin]
    exact exp_le_exp.2 (by push_cast; linarith)

theorem digits_band : ∃ c : ℝ, ∀ M k l : ℕ, Digits (1 : F) (exp (c * M)) ((band M k l).map (↑)) := by
  obtain ⟨c, hc, h⟩ := coeff_power (F := F) one_pos
  refine ⟨2 + c, fun M k l => (Digits.of_house_le (exp_pos (1 * M + c * M)).le fun q p => ?_).mono ?_⟩
  · rw [band_eq, cols, Matrix.of_apply, coeff_X_pow_mul']
    split_ifs
    · exact ⟨isIntegral_one.mul (h ..).1, (h ..).2.trans (by gcongr <;> omega)⟩
    · simp [isIntegral_zero, house_zero, exp_nonneg]
  · grw [le_exp (Fintype.card _), ← exp_add, Fintype.card_fin]
    exact exp_le_exp.2 (by linarith)

end PCurvatureTheory.Hull.Discs
