module
public import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField AbcNumberFields.UniformInequality

namespace RelationCoeff
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_nonneg₂ (x : 𝓞 F) : 0 ≤ lh x := Real.log_nonneg (le_max_left _ _)

theorem logHouse_mul_le₂ (x y : 𝓞 F) : lh (x * y) ≤ lh x + lh y := by
  have h : house ((x * y : 𝓞 F) : F) ≤ house (x : F) * house (y : F) := by
    push_cast
    exact house_mul_le _ _
  unfold lh
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact h.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem logHouse_neg (x : 𝓞 F) : lh (-x) = lh x := by
  unfold lh house
  push_cast
  rw [map_neg, norm_neg]

theorem logHouse_intCast (n : ℤ) : lh (n : 𝓞 F) = lp n := by
  have h : ((n : 𝓞 F) : F) = (n : F) := map_intCast (algebraMap (𝓞 F) F) n
  unfold lh lp
  rw [h, house_intCast, Int.cast_abs]

theorem logHouse_one₃ : lh (1 : 𝓞 F) = 0 := by
  have h := logHouse_intCast (F := F) 1
  push_cast at h
  rw [h]
  simp [lp]

theorem logHouse_zero₂ : lh (0 : 𝓞 F) = 0 := by
  have h := logHouse_intCast (F := F) 0
  push_cast at h
  rw [h]
  simp [lp]

theorem logHouse_pow_le₂ (x : 𝓞 F) (n : ℕ) : lh (x ^ n) ≤ n * lh x := by
  induction n with
  | zero => simp [logHouse_one₃]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [logHouse_mul_le₂ (x ^ n) x]

theorem lp_nonneg (n : ℤ) : 0 ≤ lp n := Real.log_nonneg (le_max_left _ _)

section Form
variable {R : Type} [CommRing R] {r : ℕ}

abbrev pointLetters (r : ℕ) : Fin 2 → Letter r := ![Letter.numer, Letter.denom]

theorem pointLetters_injective : Function.Injective (pointLetters r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem formValue_eq_rename (G : MvPolynomial (Fin 2) R) : formValue R r G = rename (pointLetters r) G := by
  unfold formValue
  rw [rename_eq_aeval]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem coeff_formValue (G : MvPolynomial (Fin 2) R) (c : Letter r →₀ ℕ) :
    (formValue R r G).coeff c = 0 ∨ ∃ u, (formValue R r G).coeff c = G.coeff u := by
  rw [formValue_eq_rename]
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (pointLetters r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ pointLetters_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem coeff_formValue_eq_zero (G : MvPolynomial (Fin 2) R) (c : Letter r →₀ ℕ) (x : Letter r)
    (hx : x ∉ Set.range (pointLetters r)) (hc : c x ≠ 0) : (formValue R r G).coeff c = 0 := by
  rw [formValue_eq_rename]
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem core_notin_range : (Letter.core : Letter r) ∉ Set.range (pointLetters r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem rest_notin_range : (Letter.rest : Letter r) ∉ Set.range (pointLetters r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp at hi

theorem prod_X_pow_eq {ι : Type} (s : Finset ι) (f : ι → Letter r) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial (Letter r) R) = monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end Form

theorem logHouse_coeff_formValue_le {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, lh (G.coeff c) ≤ o) (c : Letter r →₀ ℕ) : lh ((formValue (𝓞 F) r G).coeff c) ≤ o := by
  rcases coeff_formValue G c with h | ⟨u, h⟩
  · rw [h, logHouse_zero₂]
    exact ho
  · rw [h]
    exact hG u

theorem logHouse_coeff_form_sub_le {r : ℕ} (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, lh (G.coeff c) ≤ o) (α : 𝓞 F) (m : Letter r →₀ ℕ) (x : Letter r)
    (hx : x ∉ Set.range (pointLetters r)) (hm : m x ≠ 0) (c : Letter r →₀ ℕ) :
    lh ((C α * formValue (𝓞 F) r G - monomial m 1).coeff c) ≤ lh α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [coeff_formValue_eq_zero G m x hx hm, mul_zero, zero_sub, logHouse_neg, logHouse_one₃]
    linarith [logHouse_nonneg₂ α]
  · rw [sub_zero]
    linarith [logHouse_mul_le₂ α ((formValue (𝓞 F) r G).coeff c), logHouse_coeff_formValue_le G ho hG c]

end RelationCoeff

open RelationCoeff in
theorem relationCoeff : RelationCoeff := by
  intro F _ _ r K' G s₀ n₀ M o hr ho hG hs hn hM i c
  have hs1 : lp s₀ ≤ o := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    nlinarith [lp_nonneg s₀]
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [relation, Matrix.cons_val_zero]
    rw [← C_pow, X_pow_eq_monomial, ← pow_one (X Letter.core), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (logHouse_coeff_form_sub_le G ho hG _ _ Letter.core core_notin_range ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · have := logHouse_pow_le₂ (s₀ : 𝓞 F) r
      rw [logHouse_intCast] at this
      linarith
  · simp only [relation, Matrix.cons_val_one]
    rw [partPower, prod_X_pow_eq, ← pow_one (X Letter.rest), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    refine (logHouse_coeff_form_sub_le G ho hG _ _ Letter.rest rest_notin_range ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · rw [logHouse_intCast]
      linarith
  · simp only [relation, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [← pow_one (X Letter.zeta), ← pow_one (X Letter.beta), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h2
    · subst h1
      have := congrArg (fun m : Letter r →₀ ℕ => m Letter.zeta) h2
      simp at this
    · rw [sub_zero, logHouse_one₃]
      linarith
    · rw [zero_sub, logHouse_neg, logHouse_intCast]
      linarith
    · rw [sub_zero, logHouse_zero₂]
      linarith
  · simp only [relation, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [partGain, prod_X_pow_eq, ← pow_one (X Letter.lead), X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul, coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs <;> simp only [sub_self, sub_zero, zero_sub, logHouse_neg, logHouse_one₃, logHouse_zero₂] <;> linarith
  · simp only [relation, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    have hadd (p q : MvPolynomial (Letter r) (𝓞 F)) : (p + q).coeff c = p.coeff c + q.coeff c := by simp
    rw [← pow_one (X Letter.bezoutA), ← pow_one (X Letter.numer), ← pow_one (X Letter.bezoutB),
      ← pow_one (X Letter.denom), X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, coeff_sub, hadd, coeff_monomial, coeff_monomial, coeff_C]
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · have := congrArg (fun m : Letter r →₀ ℕ => m Letter.bezoutA) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : Letter r →₀ ℕ => m Letter.bezoutA) (h1.trans h2.symm)
      simp at this
    · have := congrArg (fun m : Letter r →₀ ℕ => m Letter.bezoutA) (h1.trans h4.symm)
      simp at this
    · rw [add_zero, sub_zero, logHouse_one₃]
      linarith
    · have := congrArg (fun m : Letter r →₀ ℕ => m Letter.bezoutB) (h5.trans h6.symm)
      simp at this
    · rw [zero_add, sub_zero, logHouse_one₃]
      linarith
    · rw [add_zero, zero_sub, logHouse_neg, logHouse_intCast]
      linarith
    · rw [add_zero, sub_zero, logHouse_zero₂]
      linarith

end AbcNumberFields.BinaryForm
